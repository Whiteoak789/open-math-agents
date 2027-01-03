import OMAStatements.S_arxiv_1906_06657_c3
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_arxiv_1906_06657_c3

namespace OMA.P_arxiv_1906_06657_c3

private lemma ex_ge_card_of_not_containsCopy {k n m : ℕ}
    {F : Finset (Finset (Fin m))} {H : Finset (Finset (Fin n))}
    (hunif : ∀ e ∈ H, e.card = k) (hfree : ¬ ContainsCopy F H) :
    H.card ≤ ex k n F := by
  classical
  unfold ex
  refine Finset.le_sup (f := Finset.card) ?_
  refine Finset.mem_filter.mpr ⟨?_, hfree⟩
  refine Finset.mem_powerset.mpr ?_
  intro e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, hunif e he⟩

private lemma containsCopy_of_ex_lt {k n m : ℕ}
    {F : Finset (Finset (Fin m))} {H : Finset (Finset (Fin n))}
    (hunif : ∀ e ∈ H, e.card = k) (hlt : ex k n F < H.card) :
    ContainsCopy F H := by
  by_contra hfree
  exact not_le_of_gt hlt (ex_ge_card_of_not_containsCopy hunif hfree)

private lemma ex_le_of_forall_bound {k n m B : ℕ}
    {F : Finset (Finset (Fin m))}
    (hB : ∀ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, e.card = k) → ¬ ContainsCopy F H → H.card ≤ B) :
    ex k n F ≤ B := by
  classical
  unfold ex
  refine Finset.sup_le ?_
  intro H hH
  rw [Finset.mem_filter] at hH
  apply hB H _ hH.2
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hH.1 he)).2

private lemma nonempty_of_lower_bound {m : ℕ} {H : Finset (Finset (Fin m))}
    (hlow : ∀ c : ℝ, 0 < c → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      (n : ℝ) ^ ((3 : ℝ) - 1 - c) < (ex 3 n H : ℝ)) :
    H.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  obtain ⟨n₀, hn₀⟩ := hlow 1 (by norm_num)
  let n := max m (n₀ + 1)
  have hlt : (n : ℝ) ^ ((3 : ℝ) - 1 - 1) < (ex 3 n (∅ : Finset (Finset (Fin m))) : ℝ) :=
    hn₀ n (by omega)
  have hex0 : ex 3 n (∅ : Finset (Finset (Fin m))) ≤ 0 := by
    apply ex_le_of_forall_bound
    intro H' _ hfree
    exfalso
    apply hfree
    exact ⟨Fin.castLEEmb (le_max_left m (n₀ + 1)), by intro e he; exact False.elim (Finset.notMem_empty e he)⟩
  have hpos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) - 1 - 1) := by
    apply Real.rpow_pos_of_pos
    exact_mod_cast (show 0 < n by omega)
  have hle0 : (ex 3 n (∅ : Finset (Finset (Fin m))) : ℝ) ≤ 0 := by exact_mod_cast hex0
  linarith

private def star3 (n : ℕ) : Finset (Finset (Fin n)) :=
  if h : 0 < n then
    let v0 : Fin n := ⟨0, h⟩
    ((Finset.univ.erase v0).powersetCard 2).image (insert v0)
  else ∅

private lemma star3_unif {n : ℕ} : ∀ e ∈ star3 n, e.card = 3 := by
  intro e he
  unfold star3 at he
  split_ifs at he with h
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    have hpcard : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
    have hv0 : (⟨0, h⟩ : Fin n) ∉ p := by
      intro hmem
      have := (Finset.mem_powersetCard.mp hp).1 hmem
      exact (Finset.mem_erase.mp this).1 rfl
    rw [Finset.card_insert_of_notMem hv0, hpcard]
  · simp at he

private lemma star3_mem_zero {n : ℕ} (h : 0 < n) {e : Finset (Fin n)} (he : e ∈ star3 n) :
    (⟨0, h⟩ : Fin n) ∈ e := by
  unfold star3 at he
  rw [dif_pos h] at he
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_insert_self _ _

private lemma star3_card {n : ℕ} (h : 0 < n) : (star3 n).card = Nat.choose (n - 1) 2 := by
  unfold star3
  rw [dif_pos h]
  let v0 : Fin n := ⟨0, h⟩
  have hinj : Set.InjOn (insert v0) (((Finset.univ.erase v0).powersetCard 2) : Set (Finset (Fin n))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 : v0 ∉ p₁ := fun hm => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hp₁).1 hm)).1 rfl
    have h2 : v0 ∉ p₂ := fun hm => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hp₂).1 hm)).1 rfl
    have := congrArg (fun s => s.erase v0) heq
    simp only [Finset.erase_insert h1, Finset.erase_insert h2] at this
    exact this
  rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ v0), Finset.card_fin]

private lemma exists_common_vertex_of_littleO {m : ℕ} {H : Finset (Finset (Fin m))}
    (hne : H.Nonempty)
    (ho : (fun n : ℕ => (ex 3 n H : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∃ v : Fin m, ∀ e ∈ H, v ∈ e := by
  have hev := ho.bound (show (0 : ℝ) < 1 / 16 by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let n := max N 6
  have hn0 : 0 < n := by omega
  have hboundR : (ex 3 n H : ℝ) ≤ (1 / 16 : ℝ) * (n : ℝ) ^ 2 := by
    have h := hN n (le_max_left N 6)
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (sq_nonneg (n : ℝ))] using h
  have hbound : 16 * ex 3 n H ≤ n ^ 2 := by
    have h1 : (16 * ex 3 n H : ℝ) ≤ (n ^ 2 : ℝ) := by linarith
    exact_mod_cast h1
  have hscard : n ^ 2 ≤ 8 * (star3 n).card := by
    rw [star3_card hn0]
    have hch : 2 * Nat.choose (n - 1) 2 = (n - 1) * (n - 2) := by
      have := Nat.choose_two_right (n - 1)
      have hdiv : 2 ∣ (n - 1) * (n - 1 - 1) := Nat.even_mul_pred_self (n - 1) |>.two_dvd
      rw [this, Nat.mul_div_cancel' hdiv]
      rfl
    have hn6 : 6 ≤ n := le_max_right N 6
    zify [show 1 ≤ n by omega, show 2 ≤ n by omega] at hch ⊢
    nlinarith
  have hlt : ex 3 n H < (star3 n).card := by
    have hpos : 0 < (star3 n).card := by nlinarith
    omega
  obtain ⟨f, hf⟩ := containsCopy_of_ex_lt star3_unif hlt
  obtain ⟨e₀, he₀⟩ := hne
  have h0in : (⟨0, hn0⟩ : Fin n) ∈ e₀.map f := star3_mem_zero hn0 (hf e₀ he₀)
  obtain ⟨v, _, hfv⟩ := Finset.mem_map.mp h0in
  refine ⟨v, fun e he => ?_⟩
  have h0e : (⟨0, hn0⟩ : Fin n) ∈ e.map f := star3_mem_zero hn0 (hf e he)
  obtain ⟨u, hu, hfu⟩ := Finset.mem_map.mp h0e
  have huv : u = v := f.injective (hfu.trans hfv.symm)
  rwa [← huv]

private lemma add_mod_eq_cancel_right {p x y₁ y₂ : ℕ} (hx : x < p) (hy₁ : y₁ < p) (hy₂ : y₂ < p)
    (h : (x + y₁) % p = (x + y₂) % p) : y₁ = y₂ := by
  have hm1 : (x + y₁) % p = if x + y₁ < p then x + y₁ else x + y₁ - p := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hm2 : (x + y₂) % p = if x + y₂ < p then x + y₂ else x + y₂ - p := by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hm1, hm2] at h
  split_ifs at h <;> omega

private def lin3Edge {n : ℕ} (hp : 0 < n / 3) (xy : Fin (n / 3) × Fin (n / 3)) : Finset (Fin n) :=
  {⟨3 * xy.1.val, by have := xy.1.isLt; omega⟩,
   ⟨3 * xy.2.val + 1, by have := xy.2.isLt; omega⟩,
   ⟨3 * ((xy.1.val + xy.2.val) % (n / 3)) + 2, by
     have := Nat.mod_lt (xy.1.val + xy.2.val) hp
     omega⟩}

private def lin3 (n : ℕ) : Finset (Finset (Fin n)) :=
  if hp : 0 < n / 3 then
    (Finset.univ : Finset (Fin (n / 3) × Fin (n / 3))).image (lin3Edge hp)
  else ∅

private lemma lin3Edge_card {n : ℕ} (hp : 0 < n / 3) (xy : Fin (n / 3) × Fin (n / 3)) :
    (lin3Edge hp xy).card = 3 := by
  unfold lin3Edge
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega

private lemma lin3Edge_inj {n : ℕ} (hp : 0 < n / 3) : Function.Injective (lin3Edge hp) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
  have hx : (⟨3 * x₁.val, by have := x₁.isLt; omega⟩ : Fin n) ∈ lin3Edge hp (x₂, y₂) := by
    rw [← heq]; simp [lin3Edge]
  have hy : (⟨3 * y₁.val + 1, by have := y₁.isLt; omega⟩ : Fin n) ∈ lin3Edge hp (x₂, y₂) := by
    rw [← heq]; simp [lin3Edge]
  simp only [lin3Edge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx hy
  have hx' : x₁.val = x₂.val := by omega
  have hy' : y₁.val = y₂.val := by omega
  exact Prod.ext (Fin.ext hx') (Fin.ext hy')

private lemma lin3_unif {n : ℕ} : ∀ e ∈ lin3 n, e.card = 3 := by
  intro e he
  unfold lin3 at he
  split_ifs at he with hp
  · obtain ⟨xy, _, rfl⟩ := Finset.mem_image.mp he
    exact lin3Edge_card hp xy
  · simp at he

private lemma lin3_card {n : ℕ} (hp : 0 < n / 3) : (lin3 n).card = (n / 3) ^ 2 := by
  unfold lin3
  rw [dif_pos hp, Finset.card_image_of_injective _ (lin3Edge_inj hp)]
  have : (Finset.univ : Finset (Fin (n / 3) × Fin (n / 3))).card = (n / 3) * (n / 3) := by
    simp [Fintype.card_prod]
  rw [show (n / 3) ^ 2 = (n / 3) * (n / 3) from sq (n / 3)]
  exact this

private lemma lin3_linear {n : ℕ} :
    ∀ e₁ ∈ lin3 n, ∀ e₂ ∈ lin3 n, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
  intro e₁ he₁ e₂ he₂ hne
  unfold lin3 at he₁ he₂
  split_ifs at he₁ he₂ with hp
  · obtain ⟨⟨x₁, y₁⟩, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨⟨x₂, y₂⟩, _, rfl⟩ := Finset.mem_image.mp he₂
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    rw [Finset.mem_inter] at ha hb
    have hxy : x₁ = x₂ ∧ y₁ = y₂ := by
      simp only [lin3Edge, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha hb
      have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
      rcases ha.1 with h1 | h1 | h1 <;> rcases ha.2 with h2 | h2 | h2 <;>
        rcases hb.1 with h3 | h3 | h3 <;> rcases hb.2 with h4 | h4 | h4
      all_goals first
        | omega
        | exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        | (have hx : x₁.val = x₂.val := by omega
           have hz : (x₁.val + y₁.val) % (n / 3) = (x₂.val + y₂.val) % (n / 3) := by omega
           rw [hx] at hz
           exact ⟨Fin.ext hx, Fin.ext (add_mod_eq_cancel_right x₂.isLt y₁.isLt y₂.isLt hz)⟩)
        | (have hy : y₁.val = y₂.val := by omega
           have hz : (y₁.val + x₁.val) % (n / 3) = (y₂.val + x₂.val) % (n / 3) := by
             rw [add_comm y₁.val, add_comm y₂.val]; omega
           rw [hy] at hz
           exact ⟨Fin.ext (add_mod_eq_cancel_right y₂.isLt x₁.isLt x₂.isLt hz), Fin.ext hy⟩)
    apply hne
    rw [hxy.1, hxy.2]
  · simp at he₁

private lemma isLinear_of_littleO {m : ℕ} {H : Finset (Finset (Fin m))}
    (ho : (fun n : ℕ => (ex 3 n H : ℝ)) =o[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2)) :
    ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1 := by
  have hev := ho.bound (show (0 : ℝ) < 1 / 72 by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let n := max N 6
  have hp : 0 < n / 3 := by omega
  have hboundR : (ex 3 n H : ℝ) ≤ (1 / 72 : ℝ) * (n : ℝ) ^ 2 := by
    have h := hN n (le_max_left N 6)
    simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_nonneg (sq_nonneg (n : ℝ))] using h
  have hbound : 72 * ex 3 n H ≤ n ^ 2 := by
    have h1 : (72 * ex 3 n H : ℝ) ≤ (n ^ 2 : ℝ) := by linarith
    exact_mod_cast h1
  have hlcard : n ^ 2 ≤ 36 * (lin3 n).card := by
    have hc : (lin3 n).card = (n / 3) ^ 2 := by
      unfold lin3
      rw [dif_pos hp, Finset.card_image_of_injective _ (lin3Edge_inj hp)]
      simp [Fintype.card_prod, sq]
    rw [hc]
    have hn6 : 6 ≤ n := le_max_right N 6
    have hdiv : n ≤ 6 * (n / 3) := by omega
    calc n ^ 2 ≤ (6 * (n / 3)) ^ 2 := Nat.pow_le_pow_left hdiv 2
      _ = 36 * (n / 3) ^ 2 := by ring
  have hlt : ex 3 n H < (lin3 n).card := by
    have hpos : 0 < (lin3 n).card := by
      have : 0 < n ^ 2 := Nat.pow_pos (by omega : 0 < n)
      omega
    omega
  obtain ⟨f, hf⟩ := containsCopy_of_ex_lt lin3_unif hlt
  intro e₁ he₁ e₂ he₂ hne
  have hne' : e₁.map f ≠ e₂.map f := by
    intro heq
    apply hne
    exact Finset.map_injective f heq
  have hle := lin3_linear (e₁.map f) (hf e₁ he₁) (e₂.map f) (hf e₂ he₂) hne'
  rw [← Finset.map_inter, Finset.card_map] at hle
  exact hle

private def HasFan {V : Type} [DecidableEq V] (t : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ (w : V) (P : Finset (Finset V)),
    P.card = t ∧
    (∀ p ∈ P, p.card = 2) ∧
    (∀ p ∈ P, w ∉ p) ∧
    (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → Disjoint p₁ p₂) ∧
    (∀ p ∈ P, insert w p ∈ H)

private lemma exists_fan_map {α β : Type} [DecidableEq α] [DecidableEq β]
    (v : α) (w : β) :
    ∀ (Q : Finset (Finset α)) (P : Finset (Finset β)),
      Q.card = P.card →
      (∀ q ∈ Q, q.card = 2) → (∀ p ∈ P, p.card = 2) →
      (∀ q ∈ Q, v ∉ q) → (∀ p ∈ P, w ∉ p) →
      (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Disjoint q₁ q₂) →
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → Disjoint p₁ p₂) →
      ∃ f : α → β,
        Set.InjOn f ((insert v (Q.biUnion id) : Finset α) : Set α) ∧
        f v = w ∧
        (insert v (Q.biUnion id)).image f = insert w (P.biUnion id) ∧
        ∀ q ∈ Q, q.image f ∈ P := by
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro P hcard _ _ _ _ _ _
    have hP : P = ∅ := Finset.card_eq_zero.mp hcard.symm
    subst hP
    exact ⟨fun _ => w, by simp, rfl, by simp, by simp⟩
  | @insert q Q' hq ih =>
    intro P hcard hQ2 hP2 hQv hPw hQd hPd
    have hPne : P.Nonempty := Finset.card_pos.mp (by rw [← hcard, Finset.card_insert_of_notMem hq]; omega)
    obtain ⟨p, hp⟩ := hPne
    let P' := P.erase p
    have hcard' : Q'.card = P'.card := by
      rw [Finset.card_erase_of_mem hp, ← hcard, Finset.card_insert_of_notMem hq]
      omega
    obtain ⟨f, hfinj, hfv, hfimg, hfQ⟩ := ih P' hcard'
      (fun x hx => hQ2 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hP2 x (Finset.mem_of_mem_erase hx))
      (fun x hx => hQv x (Finset.mem_insert_of_mem hx))
      (fun x hx => hPw x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy hne => hQd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hne)
      (fun x hx y hy hne => hPd x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hQ2 q (Finset.mem_insert_self q Q'))
    obtain ⟨c, d, hcd, hp_eq⟩ := Finset.card_eq_two.mp (hP2 p hp)
    let U' : Finset α := insert v (Q'.biUnion id)
    let W' : Finset β := insert w (P'.biUnion id)
    have ha_not : a ∉ U' := by
      intro hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hQv {a, b} (Finset.mem_insert_self _ _) (by simp)
      · obtain ⟨q', hq', haq'⟩ := Finset.mem_biUnion.mp hm
        have hdisj := hQd {a, b} (Finset.mem_insert_self _ _) q' (Finset.mem_insert_of_mem hq')
          (fun heq => hq (heq ▸ hq'))
        exact Finset.disjoint_left.mp hdisj (by simp) haq'
    have hb_not : b ∉ U' := by
      intro hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hQv {a, b} (Finset.mem_insert_self _ _) (by simp)
      · obtain ⟨q', hq', hbq'⟩ := Finset.mem_biUnion.mp hm
        have hdisj := hQd {a, b} (Finset.mem_insert_self _ _) q' (Finset.mem_insert_of_mem hq')
          (fun heq => hq (heq ▸ hq'))
        exact Finset.disjoint_left.mp hdisj (by simp) hbq'
    have hc_not : c ∉ W' := by
      intro hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hPw p hp (by rw [hp_eq]; simp)
      · obtain ⟨p', hp', hcp'⟩ := Finset.mem_biUnion.mp hm
        have hdisj := hPd p hp p' (Finset.mem_of_mem_erase hp') (fun heq => (Finset.mem_erase.mp hp').1 heq.symm)
        exact Finset.disjoint_left.mp hdisj (by rw [hp_eq]; simp) hcp'
    have hd_not : d ∉ W' := by
      intro hm
      rw [Finset.mem_insert] at hm
      rcases hm with rfl | hm
      · exact hPw p hp (by rw [hp_eq]; simp)
      · obtain ⟨p', hp', hdp'⟩ := Finset.mem_biUnion.mp hm
        have hdisj := hPd p hp p' (Finset.mem_of_mem_erase hp') (fun heq => (Finset.mem_erase.mp hp').1 heq.symm)
        exact Finset.disjoint_left.mp hdisj (by rw [hp_eq]; simp) hdp'
    let g : α → β := fun x => if x = a then c else if x = b then d else f x
    have hg_eq_on : ∀ x ∈ U', g x = f x := by
      intro x hx
      have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
      have hxb : x ≠ b := fun h => hb_not (h ▸ hx)
      simp [g, hxa, hxb]
    have hU_eq : insert v ((insert ({a, b} : Finset α) Q').biUnion id) = insert a (insert b U') := by
      ext x; simp [U', or_left_comm]
    have hW_eq : insert w (P.biUnion id) = insert c (insert d W') := by
      have hP_ins : insert p P' = P := Finset.insert_erase hp
      ext x
      rw [← hP_ins, hp_eq]
      simp [W', or_left_comm]
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · rw [hU_eq]
      intro x hx y hy hxy
      have hx' : x = a ∨ x = b ∨ x ∈ U' := by simpa using hx
      have hy' : y = a ∨ y = b ∨ y ∈ U' := by simpa using hy
      have hfmem : ∀ z ∈ U', f z ∈ W' := fun z hz => by
        change f z ∈ insert w (P'.biUnion id)
        rw [← hfimg]; exact Finset.mem_image_of_mem f hz
      rcases hx' with rfl | rfl | hxU <;> rcases hy' with rfl | rfl | hyU
      · rfl
      · exfalso; apply hcd; simpa [g, hab, hab.symm] using hxy
      · exfalso; apply hc_not
        have : g y = f y := hg_eq_on y hyU
        have : c = f y := by simpa [g, this] using hxy
        rw [this]; exact hfmem y hyU
      · exfalso; apply hcd.symm; simpa [g, hab, hab.symm] using hxy
      · rfl
      · exfalso; apply hd_not
        have : g y = f y := hg_eq_on y hyU
        have : d = f y := by simpa [g, hab.symm, this] using hxy
        rw [this]; exact hfmem y hyU
      · exfalso; apply hc_not
        have : g x = f x := hg_eq_on x hxU
        have : f x = c := by simpa [g, this] using hxy
        rw [← this]; exact hfmem x hxU
      · exfalso; apply hd_not
        have : g x = f x := hg_eq_on x hxU
        have : f x = d := by simpa [g, hab.symm, this] using hxy
        rw [← this]; exact hfmem x hxU
      · exact hfinj hxU hyU (by rw [← hg_eq_on x hxU, ← hg_eq_on y hyU]; exact hxy)
    · rw [hg_eq_on v (Finset.mem_insert_self v _)]; exact hfv
    · rw [hU_eq, hW_eq, Finset.image_insert, Finset.image_insert]
      have hga : g a = c := by simp [g]
      have hgb : g b = d := by simp [g, hab.symm]
      have himgU : U'.image g = W' := by
        change U'.image g = insert w (P'.biUnion id)
        rw [← hfimg]
        exact Finset.image_congr hg_eq_on
      rw [hga, hgb, himgU]
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have : ({a, b} : Finset α).image g = p := by
          rw [hp_eq]; simp [g, hab.symm]
        rw [this]; exact hp
      · have heq : x.image g = x.image f := by
          apply Finset.image_congr
          intro z hz
          exact hg_eq_on z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x, hx, hz⟩))
        rw [heq]; exact Finset.mem_of_mem_erase (hfQ x hx)

private lemma containsCopy_of_hasFan {m n : ℕ} {H : Finset (Finset (Fin m))}
    {H' : Finset (Finset (Fin n))}
    (hunif : ∀ e ∈ H, e.card = 3)
    {v : Fin m} (hv : ∀ e ∈ H, v ∈ e)
    (hlin : ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1)
    (hmn : m ≤ n)
    (hfan : HasFan H.card H') :
    ContainsCopy H H' := by
  let Q : Finset (Finset (Fin m)) := H.image (fun e => e.erase v)
  have hQcard : Q.card = H.card := by
    apply Finset.card_image_of_injOn
    intro e₁ he₁ e₂ he₂ heq
    have := congrArg (insert v) heq
    rwa [Finset.insert_erase (hv e₁ he₁), Finset.insert_erase (hv e₂ he₂)] at this
  have hQ2 : ∀ q ∈ Q, q.card = 2 := by
    intro q hq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.card_erase_of_mem (hv e he), hunif e he]
  have hQv : ∀ q ∈ Q, v ∉ q := by
    intro q hq
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.notMem_erase v e
  have hQd : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → Disjoint q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hq₂
    have hene : e₁ ≠ e₂ := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxv : x ≠ v := (Finset.mem_erase.mp hx1).1
    have hsub : ({v, x} : Finset (Fin m)) ⊆ e₁ ∩ e₂ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter]
      rcases hz with rfl | rfl
      · exact ⟨hv e₁ he₁, hv e₂ he₂⟩
      · exact ⟨Finset.mem_of_mem_erase hx1, Finset.mem_of_mem_erase hx2⟩
    have hcard2 : ({v, x} : Finset (Fin m)).card = 2 := Finset.card_pair hxv.symm
    have hle := hlin e₁ he₁ e₂ he₂ hene
    have := Finset.card_le_card hsub
    omega
  obtain ⟨w, P, hPcard, hP2, hPw, hPd, hPH⟩ := hfan
  obtain ⟨f₀, hf₀inj, hf₀v, hf₀img, hf₀Q⟩ :=
    exists_fan_map v w Q P (hQcard.trans hPcard.symm) hQ2 hP2 hQv hPw hQd hPd
  let U : Finset (Fin m) := insert v (Q.biUnion id)
  let W : Finset (Fin n) := insert w (P.biUnion id)
  have hWcard : W.card = U.card := by
    change (insert w (P.biUnion id)).card = (insert v (Q.biUnion id)).card
    rw [← hf₀img, Finset.card_image_of_injOn hf₀inj]
  have hcomp_le : Uᶜ.card ≤ Wᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin, hWcard]
    exact Nat.sub_le_sub_right hmn U.card
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {x : Fin m // x ∈ Uᶜ} ≤ Fintype.card {y : Fin n // y ∈ Wᶜ} by
      simpa only [Fintype.card_coe] using hcomp_le)
  let ffun : Fin m → Fin n := fun x =>
    if hx : x ∈ U then f₀ x else (g ⟨x, Finset.mem_compl.mpr hx⟩).val
  have hfinj : Function.Injective ffun := by
    intro x y hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
    · simp only [ffun, dif_pos hx, dif_pos hy] at hxy
      exact hf₀inj hx hy hxy
    · exfalso
      simp only [ffun, dif_pos hx, dif_neg hy] at hxy
      have h1 : f₀ x ∈ W := by
        change f₀ x ∈ insert w (P.biUnion id)
        rw [← hf₀img]; exact Finset.mem_image_of_mem f₀ hx
      have h2 : (g ⟨y, Finset.mem_compl.mpr hy⟩).val ∉ W :=
        Finset.mem_compl.mp (g ⟨y, Finset.mem_compl.mpr hy⟩).property
      exact h2 (hxy ▸ h1)
    · exfalso
      simp only [ffun, dif_neg hx, dif_pos hy] at hxy
      have h1 : f₀ y ∈ W := by
        change f₀ y ∈ insert w (P.biUnion id)
        rw [← hf₀img]; exact Finset.mem_image_of_mem f₀ hy
      have h2 : (g ⟨x, Finset.mem_compl.mpr hx⟩).val ∉ W :=
        Finset.mem_compl.mp (g ⟨x, Finset.mem_compl.mpr hx⟩).property
      exact h2 (hxy.symm ▸ h1)
    · simp only [ffun, dif_neg hx, dif_neg hy] at hxy
      have := g.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
  refine ⟨⟨ffun, hfinj⟩, fun e he => ?_⟩
  have hqmem : e.erase v ∈ Q := Finset.mem_image_of_mem _ he
  have hsubU : e ⊆ U := by
    intro x hx
    by_cases hxv : x = v
    · rw [hxv]; exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e.erase v, hqmem, Finset.mem_erase.mpr ⟨hxv, hx⟩⟩)
  have hmap_eq : e.map ⟨ffun, hfinj⟩ = insert w ((e.erase v).image f₀) := by
    ext y
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Function.Embedding.coeFn_mk, ffun, dif_pos (hsubU hx)]
      by_cases hxv : x = v
      · rw [hxv, hf₀v]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem f₀ (Finset.mem_erase.mpr ⟨hxv, hx⟩))
    · intro hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact ⟨v, hv e he, by simp [ffun, dif_pos (hsubU (hv e he)), hf₀v]⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hxe : x ∈ e := Finset.mem_of_mem_erase hx
        exact ⟨x, hxe, by simp [ffun, dif_pos (hsubU hxe)]⟩
  rw [hmap_eq]
  exact hPH _ (hf₀Q _ hqmem)

private lemma greedy_edge_coloring {n Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ G : Finset (Finset (Fin n)),
      (∀ p ∈ G, p.card = 2) →
      (∀ u : Fin n, (G.filter (fun p => u ∈ p)).card ≤ Δ) →
      ∃ c : Finset (Fin n) → Fin (2 * Δ),
        ∀ p₁ ∈ G, ∀ p₂ ∈ G, p₁ ≠ p₂ → c p₁ = c p₂ → Disjoint p₁ p₂ := by
  intro G
  induction G using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
  | @insert p G' hp ih =>
    intro h2 hdeg
    have hdeg' : ∀ u : Fin n, (G'.filter (fun q => u ∈ q)).card ≤ Δ := by
      intro u
      calc (G'.filter (fun q => u ∈ q)).card
          ≤ ((insert p G').filter (fun q => u ∈ q)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert p G'))
        _ ≤ Δ := hdeg u
    obtain ⟨c, hc⟩ := ih (fun q hq => h2 q (Finset.mem_insert_of_mem hq)) hdeg'
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (h2 p (Finset.mem_insert_self p G'))
    let confl := G'.filter (fun q => ¬ Disjoint q {u, v})
    have hconfl_sub : confl ⊆ G'.filter (fun q => u ∈ q) ∪ G'.filter (fun q => v ∈ q) := by
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rw [Finset.not_disjoint_iff] at hq
      obtain ⟨x, hxq, hxp⟩ := hq.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxp
      rcases hxp with rfl | rfl
      · exact Or.inl ⟨hq.1, hxq⟩
      · exact Or.inr ⟨hq.1, hxq⟩
    have hdu : (G'.filter (fun q => u ∈ q)).card ≤ Δ - 1 := by
      have hfull := hdeg u
      rw [Finset.filter_insert, if_pos (by simp),
          Finset.card_insert_of_notMem (fun hm => hp (Finset.mem_filter.mp hm).1)] at hfull
      omega
    have hdv : (G'.filter (fun q => v ∈ q)).card ≤ Δ - 1 := by
      have hfull := hdeg v
      rw [Finset.filter_insert, if_pos (by simp),
          Finset.card_insert_of_notMem (fun hm => hp (Finset.mem_filter.mp hm).1)] at hfull
      omega
    have hused_lt : (confl.image c).card < (Finset.univ : Finset (Fin (2 * Δ))).card := by
      calc (confl.image c).card
          ≤ confl.card := Finset.card_image_le
        _ ≤ (G'.filter (fun q => u ∈ q) ∪ G'.filter (fun q => v ∈ q)).card :=
            Finset.card_le_card hconfl_sub
        _ ≤ (G'.filter (fun q => u ∈ q)).card + (G'.filter (fun q => v ∈ q)).card :=
            Finset.card_union_le _ _
        _ ≤ (Δ - 1) + (Δ - 1) := Nat.add_le_add hdu hdv
        _ < 2 * Δ := by omega
        _ = (Finset.univ : Finset (Fin (2 * Δ))).card := by simp
    have hne : ((Finset.univ : Finset (Fin (2 * Δ))) \ confl.image c).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin (2 * Δ))) ⊆ confl.image c :=
        Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact not_le_of_gt hused_lt (Finset.card_le_card hsub)
    obtain ⟨col, hcol⟩ := hne
    have hcol_not : col ∉ confl.image c := (Finset.mem_sdiff.mp hcol).2
    let c' : Finset (Fin n) → Fin (2 * Δ) := fun q => if q = {u, v} then col else c q
    refine ⟨c', fun p₁ hp₁ p₂ hp₂ hne hceq => ?_⟩
    rw [Finset.mem_insert] at hp₁ hp₂
    rcases hp₁ with rfl | hp₁ <;> rcases hp₂ with rfl | hp₂
    · exact False.elim (hne rfl)
    · have hp₂ne : p₂ ≠ {u, v} := fun h => hp (h ▸ hp₂)
      simp only [c', if_true, if_neg hp₂ne] at hceq
      by_contra hnd
      have hmem : p₂ ∈ confl := Finset.mem_filter.mpr ⟨hp₂, by rwa [disjoint_comm]⟩
      exact hcol_not (Finset.mem_image.mpr ⟨p₂, hmem, hceq.symm⟩)
    · have hp₁ne : p₁ ≠ {u, v} := fun h => hp (h ▸ hp₁)
      simp only [c', if_neg hp₁ne, if_true] at hceq
      by_contra hnd
      have hmem : p₁ ∈ confl := Finset.mem_filter.mpr ⟨hp₁, hnd⟩
      exact hcol_not (Finset.mem_image.mpr ⟨p₁, hmem, hceq⟩)
    · have hp₁ne : p₁ ≠ {u, v} := fun h => hp (h ▸ hp₁)
      have hp₂ne : p₂ ≠ {u, v} := fun h => hp (h ▸ hp₂)
      simp only [c', if_neg hp₁ne, if_neg hp₂ne] at hceq
      exact hc p₁ hp₁ p₂ hp₂ hne hceq

private lemma heavy_pair_deg_le {n t : ℕ} (ht : 2 ≤ t)
    {H' : Finset (Finset (Fin n))} (hunif : ∀ e ∈ H', e.card = 3)
    (hnofan : ¬ HasFan t H')
    (G : Finset (Finset (Fin n)))
    (hG : G = ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun p => 2 * t - 1 ≤ (Finset.univ.filter (fun w => insert w p ∈ H')).card)) :
    ∀ v : Fin n, (G.filter (fun p => v ∈ p)).card ≤ t - 1 := by
  intro v
  by_contra hgt
  rw [not_le] at hgt
  have hge : t ≤ (G.filter (fun p => v ∈ p)).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  have hS_other : ∀ p ∈ S, ∃ u : Fin n, u ≠ v ∧ p = {v, u} := by
    intro p hp
    have hpg := Finset.mem_filter.mp (hSsub hp)
    rw [hG] at hpg
    have h2 : p.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpg.1).1).2
    have hvp : v ∈ p := hpg.2
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (show (p.erase v).card = 1 by rw [Finset.card_erase_of_mem hvp, h2])
    refine ⟨u, ?_, ?_⟩
    · have : u ∈ p.erase v := by rw [hu]; simp
      exact (Finset.mem_erase.mp this).1
    · rw [← Finset.insert_erase hvp, hu]
  -- Take U2 := (S.biUnion id).erase v
  let U2 : Finset (Fin n) := (S.biUnion id).erase v
  have hU2_card : U2.card = t := by
    have hmap : S.image (fun p => p.erase v) = U2.image (fun u => {u}) := by
      ext q
      constructor
      · intro hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨u, huv, rfl⟩ := hS_other p hp
        refine Finset.mem_image.mpr ⟨u, ?_, ?_⟩
        · exact Finset.mem_erase.mpr ⟨huv, Finset.mem_biUnion.mpr ⟨{v, u}, hp, by simp⟩⟩
        · ext x; simp [huv.symm]
      · intro hq
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
        have huv : u ≠ v := (Finset.mem_erase.mp hu).1
        obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase hu)
        obtain ⟨u', huv', rfl⟩ := hS_other p hp
        have huu' : u = u' := by
          simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hup
          exact hup.resolve_left huv
        subst huu'
        refine Finset.mem_image.mpr ⟨{v, u}, hp, ?_⟩
        ext x; simp [huv.symm]
    have h1 : (S.image (fun p => p.erase v)).card = S.card := by
      apply Finset.card_image_of_injOn
      intro p₁ hp₁ p₂ hp₂ heq
      have hvp₁ : v ∈ p₁ := (Finset.mem_filter.mp (hSsub hp₁)).2
      have hvp₂ : v ∈ p₂ := (Finset.mem_filter.mp (hSsub hp₂)).2
      have := congrArg (insert v) heq
      rwa [Finset.insert_erase hvp₁, Finset.insert_erase hvp₂] at this
    have h2 : (U2.image (fun u => ({u} : Finset (Fin n)))).card = U2.card := by
      apply Finset.card_image_of_injective
      intro x y h
      exact Finset.singleton_injective h
    rw [← h2, ← hmap, h1, hScard]
  have hU2_pair : ∀ u ∈ U2, {v, u} ∈ G ∧ u ≠ v := by
    intro u hu
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    obtain ⟨p, hp, hup⟩ := Finset.mem_biUnion.mp (Finset.mem_of_mem_erase hu)
    obtain ⟨u', huv', rfl⟩ := hS_other p hp
    have huu' : u = u' := by
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hup
      exact hup.resolve_left huv
    subst huu'
    exact ⟨(Finset.mem_filter.mp (hSsub hp)).1, huv⟩
  -- Build an injection g : U2 → Fin n avoiding U2 and v with insert (g u) {v, u} ∈ H'
  have hbuild : ∀ T : Finset (Fin n), T ⊆ U2 →
      ∃ g : Fin n → Fin n,
        Set.InjOn g (T : Set (Fin n)) ∧
        (∀ u ∈ T, g u ∉ U2 ∧ g u ≠ v ∧ insert (g u) {v, u} ∈ H') := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨id, by simp, by simp⟩
    | @insert u T' hu ih =>
      intro hsub
      obtain ⟨g, hginj, hgprop⟩ := ih (Finset.Subset.trans (Finset.subset_insert u T') hsub)
      have huU : u ∈ U2 := hsub (Finset.mem_insert_self u T')
      have ⟨huG, huv⟩ := hU2_pair u huU
      rw [hG] at huG
      let A := Finset.univ.filter (fun w => insert w {v, u} ∈ H')
      have hAcard : 2 * t - 1 ≤ A.card := (Finset.mem_filter.mp huG).2
      let B := U2.erase u ∪ T'.image g
      have hT'_lt : T'.card ≤ t - 1 := by
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu, hU2_card] at this
        omega
      have hBcard : B.card ≤ 2 * t - 2 := by
        calc B.card
            ≤ (U2.erase u).card + (T'.image g).card := Finset.card_union_le _ _
          _ ≤ (U2.erase u).card + T'.card := Nat.add_le_add_left Finset.card_image_le _
          _ = (t - 1) + T'.card := by rw [Finset.card_erase_of_mem huU, hU2_card]
          _ ≤ (t - 1) + (t - 1) := Nat.add_le_add_left hT'_lt _
          _ = 2 * t - 2 := by omega
      have hABne : (A \ B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        omega
      obtain ⟨w, hw⟩ := hABne
      have hwA : insert w {v, u} ∈ H' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hwB : w ∉ B := (Finset.mem_sdiff.mp hw).2
      have hw_not_pair : w ∉ ({v, u} : Finset (Fin n)) := by
        intro hm
        have := hunif _ hwA
        rw [Finset.insert_eq_of_mem hm, Finset.card_pair huv.symm] at this
        omega
      have hwv : w ≠ v := fun h => hw_not_pair (by simp [h])
      have hwu : w ≠ u := fun h => hw_not_pair (by simp [h])
      have hw_not_U2 : w ∉ U2 := by
        intro hm
        exact hwB (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, hm⟩))
      have hw_not_img : w ∉ T'.image g := fun hm => hwB (Finset.mem_union_right _ hm)
      let g' : Fin n → Fin n := fun x => if x = u then w else g x
      refine ⟨g', ?_, ?_⟩
      · intro x hx y hy hxy
        have hx' : x = u ∨ x ∈ T' := by simpa using hx
        have hy' : y = u ∨ y ∈ T' := by simpa using hy
        rcases hx' with hx_eq | hxT <;> rcases hy' with hy_eq | hyT
        · exact hx_eq.trans hy_eq.symm
        · have hyu : y ≠ u := fun h => hu (h ▸ hyT)
          simp only [g', hx_eq, if_true, if_neg hyu] at hxy
          exact False.elim (hw_not_img (Finset.mem_image.mpr ⟨y, hyT, hxy.symm⟩))
        · have hxu : x ≠ u := fun h => hu (h ▸ hxT)
          simp only [g', hy_eq, if_neg hxu, if_true] at hxy
          exact False.elim (hw_not_img (Finset.mem_image.mpr ⟨x, hxT, hxy⟩))
        · have hxu : x ≠ u := fun h => hu (h ▸ hxT)
          have hyu : y ≠ u := fun h => hu (h ▸ hyT)
          simp only [g', if_neg hxu, if_neg hyu] at hxy
          exact hginj hxT hyT hxy
      · intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · simpa [g'] using ⟨hw_not_U2, hwv, hwA⟩
        · have hxu : x ≠ u := fun h => hu (h ▸ hx)
          simpa [g', if_neg hxu] using hgprop x hx
  obtain ⟨g, hginj, hgprop⟩ := hbuild U2 (Finset.Subset.refl U2)
  let P : Finset (Finset (Fin n)) := U2.image (fun u => {u, g u})
  apply hnofan
  refine ⟨v, P, ?_, ?_, ?_, ?_, ?_⟩
  · have hinj : Set.InjOn (fun u => ({u, g u} : Finset (Fin n))) (U2 : Set (Fin n)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      have hmem : u₁ ∈ ({u₂, g u₂} : Finset (Fin n)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact hmem.resolve_right (fun h => (hgprop u₂ hu₂).1 (h ▸ hu₁))
    rw [Finset.card_image_of_injOn hinj, hU2_card]
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    have hne : u ≠ g u := fun h => (hgprop u hu).1 (h ▸ hu)
    exact Finset.card_pair hne
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨(hU2_pair u hu).2.symm, (hgprop u hu).2.1.symm⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hp₂
    have hune : u₁ ≠ u₂ := fun h => hne (by rw [h])
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
    · exact hune h
    · exact (hgprop u₂ hu₂).1 (h ▸ hu₁)
    · exact (hgprop u₁ hu₁).1 (h ▸ hu₂)
    · exact hune (hginj hu₁ hu₂ h)
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    have heq : insert v ({u, g u} : Finset (Fin n)) = insert (g u) {v, u} := by
      ext x; simp; tauto
    rw [heq]
    exact (hgprop u hu).2.2

private lemma card_le_of_not_hasFan {n t : ℕ} (ht : 1 ≤ t)
    {H' : Finset (Finset (Fin n))} (hunif : ∀ e ∈ H', e.card = 3)
    (hnofan : ¬ HasFan t H') :
    H'.card ≤ 6 * t * t * n := by
  by_cases ht1 : t = 1
  · subst ht1
    have hemp : H' = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [hunif e he]; omega)
      obtain ⟨w, hw⟩ := hne
      apply hnofan
      refine ⟨w, {e.erase w}, Finset.card_singleton _, ?_, ?_, ?_, ?_⟩
      · intro p hp; rw [Finset.mem_singleton.mp hp, Finset.card_erase_of_mem hw, hunif e he]
      · intro p hp; rw [Finset.mem_singleton.mp hp]; exact Finset.notMem_erase w e
      · intro p₁ hp₁ p₂ hp₂ hne
        rw [Finset.mem_singleton.mp hp₁, Finset.mem_singleton.mp hp₂] at hne
        exact False.elim (hne rfl)
      · intro p hp; rw [Finset.mem_singleton.mp hp, Finset.insert_erase hw]; exact he
    simp [hemp]
  have ht2 : 2 ≤ t := by omega
  let G : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun p => 2 * t - 1 ≤ (Finset.univ.filter (fun w => insert w p ∈ H')).card)
  let E₁ : Finset (Finset (Fin n)) := H'.filter (fun e => ∃ p ∈ G, p ⊆ e)
  let E₂ : Finset (Finset (Fin n)) := H'.filter (fun e => ∀ p ∈ G, ¬ (p ⊆ e))
  have hsplit : H'.card = E₁.card + E₂.card := by
    have hunion : E₁ ∪ E₂ = H' := by
      ext e
      simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
      by_cases h : ∃ p ∈ G, p ⊆ e
      · simp [h]
      · simp [h]
        intro he p hpG hpe
        exact h ⟨p, hpG, hpe⟩
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      obtain ⟨p, hpG, hpe⟩ := (Finset.mem_filter.mp he1).2
      exact (Finset.mem_filter.mp he2).2 p hpG hpe
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hE1 : E₁.card ≤ 2 * t * t * n := by
    have hdeg := heavy_pair_deg_le ht2 hunif hnofan G rfl
    have hG2 : ∀ p ∈ G, p.card = 2 := fun p hp =>
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
    obtain ⟨c, hc⟩ := greedy_edge_coloring (show 1 ≤ t - 1 by omega) G hG2 hdeg
    let M : Fin (2 * (t - 1)) → Finset (Finset (Fin n)) := fun j => G.filter (fun p => c p = j)
    let bucket : Fin (2 * (t - 1)) → Fin n → Finset (Finset (Fin n)) := fun j w =>
      ((M j).filter (fun p => insert w p ∈ H')).image (insert w)
    have hE1_sub : E₁ ⊆ Finset.univ.biUnion (fun j => Finset.univ.biUnion (fun w => bucket j w)) := by
      intro e he
      obtain ⟨heH, p, hpG, hpe⟩ := Finset.mem_filter.mp he
      have hcard_diff : (e \ p).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hpe
        have he3 := hunif e heH
        have hp2 := hG2 p hpG
        omega
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard_diff
      have he_eq : insert w p = e := by
        have hwp : w ∈ e \ p := by rw [hw]; simp
        ext x
        constructor
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact (Finset.mem_sdiff.mp hwp).1
          · exact hpe hx
        · intro hx
          by_cases hxp : x ∈ p
          · exact Finset.mem_insert_of_mem hxp
          · have : x ∈ e \ p := Finset.mem_sdiff.mpr ⟨hx, hxp⟩
            rw [hw, Finset.mem_singleton] at this
            rw [this]; exact Finset.mem_insert_self w p
      refine Finset.mem_biUnion.mpr ⟨c p, Finset.mem_univ _, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨p, ?_, he_eq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpG, rfl⟩, he_eq ▸ heH⟩
    have hbucket_le : ∀ j w, (bucket j w).card ≤ t := by
      intro j w
      refine le_trans Finset.card_image_le ?_
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq (show t ≤ ((M j).filter (fun p => insert w p ∈ H')).card by omega)
      apply hnofan
      refine ⟨w, P, hPcard, ?_, ?_, ?_, ?_⟩
      · intro p hp
        exact hG2 p (Finset.mem_filter.mp (Finset.mem_filter.mp (hPsub hp)).1).1
      · intro p hp hwp
        have hins := (Finset.mem_filter.mp (hPsub hp)).2
        have h2 := hG2 p (Finset.mem_filter.mp (Finset.mem_filter.mp (hPsub hp)).1).1
        have h3 := hunif _ hins
        rw [Finset.insert_eq_of_mem hwp, h2] at h3
        omega
      · intro p₁ hp₁ p₂ hp₂ hne
        have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (hPsub hp₁)).1
        have h2 := Finset.mem_filter.mp (Finset.mem_filter.mp (hPsub hp₂)).1
        exact hc p₁ h1.1 p₂ h2.1 hne (h1.2.trans h2.2.symm)
      · intro p hp
        exact (Finset.mem_filter.mp (hPsub hp)).2
    calc E₁.card
        ≤ (Finset.univ.biUnion (fun j => Finset.univ.biUnion (fun w => bucket j w))).card :=
          Finset.card_le_card hE1_sub
      _ ≤ ∑ j : Fin (2 * (t - 1)), (Finset.univ.biUnion (fun w => bucket j w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ j : Fin (2 * (t - 1)), ∑ w : Fin n, (bucket j w).card :=
          Finset.sum_le_sum (fun j _ => Finset.card_biUnion_le)
      _ ≤ ∑ _j : Fin (2 * (t - 1)), ∑ _w : Fin n, t :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun w _ => hbucket_le j w))
      _ = 2 * (t - 1) * (n * t) := by simp
      _ = 2 * (t - 1) * t * n := by ring
      _ ≤ 2 * t * t * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right t (by omega))
  have hE2 : E₂.card ≤ 4 * t * t * n := by
    let L : Fin n → Finset (Finset (Fin n)) := fun v =>
      (E₂.filter (fun e => v ∈ e)).image (fun e => e.erase v)
    have hE2_sub : E₂ ⊆ Finset.univ.biUnion (fun v => (L v).image (insert v)) := by
      intro e he
      have hne : e.Nonempty := Finset.card_pos.mp (by rw [hunif e (Finset.mem_filter.mp he).1]; omega)
      obtain ⟨v, hv⟩ := hne
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨e.erase v, ?_, Finset.insert_erase hv⟩
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩, rfl⟩
    have hL_le : ∀ v : Fin n, (L v).card ≤ 4 * t * t := by
      intro v
      have hL2 : ∀ q ∈ L v, q.card = 2 := by
        intro q hq
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        have he' := Finset.mem_filter.mp he
        rw [Finset.card_erase_of_mem he'.2, hunif e (Finset.mem_filter.mp he'.1).1]
      have hLv_not : ∀ q ∈ L v, v ∉ q := by
        intro q hq
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.notMem_erase v e
      have hLv_mem : ∀ q ∈ L v, insert v q ∈ E₂ := by
        intro q hq
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        have he' := Finset.mem_filter.mp he
        rw [Finset.insert_erase he'.2]
        exact he'.1
      let valid := (L v).powerset.filter (fun M => ∀ p₁ ∈ M, ∀ p₂ ∈ M, p₁ ≠ p₂ → Disjoint p₁ p₂)
      have hvalne : valid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩⟩
      obtain ⟨M, hMmem, hMmax⟩ := valid.exists_max_image Finset.card hvalne
      have hMsub : M ⊆ L v := Finset.mem_powerset.mp (Finset.mem_filter.mp hMmem).1
      have hMdisj := (Finset.mem_filter.mp hMmem).2
      have hMcard : M.card ≤ t - 1 := by
        by_contra hgt
        rw [not_le] at hgt
        obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq (show t ≤ M.card by omega)
        apply hnofan
        exact ⟨v, P, hPcard,
          fun p hp => hL2 p (hMsub (hPsub hp)),
          fun p hp => hLv_not p (hMsub (hPsub hp)),
          fun p₁ hp₁ p₂ hp₂ hne => hMdisj p₁ (hPsub hp₁) p₂ (hPsub hp₂) hne,
          fun p hp => (Finset.mem_filter.mp (hLv_mem p (hMsub (hPsub hp)))).1⟩
      let S : Finset (Fin n) := M.biUnion id
      have hScard : S.card ≤ 2 * (t - 1) := by
        calc S.card
            ≤ ∑ p ∈ M, p.card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ M, 2 := Finset.sum_le_sum (fun p hp => le_of_eq (hL2 p (hMsub hp)))
          _ = M.card * 2 := by simp
          _ ≤ 2 * (t - 1) := by omega
      have hL_cover : L v ⊆ S.biUnion (fun u => (L v).filter (fun q => u ∈ q)) := by
        intro q hq
        by_contra hnot
        have hqdisj : ∀ p ∈ M, Disjoint p q := by
          intro p hp
          rw [Finset.disjoint_left]
          intro u hup huq
          apply hnot
          refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_biUnion.mpr ⟨p, hp, hup⟩, ?_⟩
          exact Finset.mem_filter.mpr ⟨hq, huq⟩
        have hqnotM : q ∉ M := by
          intro hqM
          have hne : q.Nonempty := Finset.card_pos.mp (by rw [hL2 q hq]; omega)
          obtain ⟨u, hu⟩ := hne
          exact Finset.disjoint_left.mp (hqdisj q hqM) hu hu
        have hvalid' : insert q M ∈ valid := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hq hMsub), ?_⟩
          intro p₁ hp₁ p₂ hp₂ hne
          rcases Finset.mem_insert.mp hp₁ with hp₁eq | hp₁ <;>
            rcases Finset.mem_insert.mp hp₂ with hp₂eq | hp₂
          · exact False.elim (hne (hp₁eq.trans hp₂eq.symm))
          · rw [hp₁eq]; exact (hqdisj p₂ hp₂).symm
          · rw [hp₂eq]; exact hqdisj p₁ hp₁
          · exact hMdisj p₁ hp₁ p₂ hp₂ hne
        have := hMmax (insert q M) hvalid'
        rw [Finset.card_insert_of_notMem hqnotM] at this
        omega
      have hdeg_le : ∀ u ∈ S, ((L v).filter (fun q => u ∈ q)).card ≤ 2 * t - 2 := by
        intro u _
        by_cases huv : u = v
        · have : (L v).filter (fun q => u ∈ q) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            have hq' := Finset.mem_filter.mp hq
            exact hLv_not q hq'.1 (huv ▸ hq'.2)
          simp [this]
        · let p : Finset (Fin n) := {v, u}
          have hp2 : p.card = 2 := Finset.card_pair (Ne.symm huv)
          let A := Finset.univ.filter (fun w => insert w p ∈ H')
          have himg_sub : ((L v).filter (fun q => u ∈ q)).image (fun q => q.erase u) ⊆
              A.image (fun w => {w}) := by
            intro r hr
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hr
            have hqL : q ∈ L v := (Finset.mem_filter.mp hq).1
            have huq : u ∈ q := (Finset.mem_filter.mp hq).2
            have hrcard : (q.erase u).card = 1 := by rw [Finset.card_erase_of_mem huq, hL2 q hqL]
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrcard
            refine Finset.mem_image.mpr ⟨w, ?_, hw.symm⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
            have hq_eq : q = {u, w} := by
              rw [← Finset.insert_erase huq, hw]
            have hins_eq : insert w p = insert v q := by
              rw [hq_eq]; ext x; simp [p]; tauto
            rw [hins_eq]
            exact (Finset.mem_filter.mp (hLv_mem q hqL)).1
          have hinj_er : Set.InjOn (fun q => q.erase u) (((L v).filter (fun q => u ∈ q)) : Set (Finset (Fin n))) := by
            intro q₁ hq₁ q₂ hq₂ heq
            have := congrArg (insert u) heq
            rwa [Finset.insert_erase (Finset.mem_filter.mp hq₁).2,
                 Finset.insert_erase (Finset.mem_filter.mp hq₂).2] at this
          by_cases hne : ((L v).filter (fun q => u ∈ q)).Nonempty
          · obtain ⟨q₀, hq₀⟩ := hne
            have hq₀L : q₀ ∈ L v := (Finset.mem_filter.mp hq₀).1
            have huq₀ : u ∈ q₀ := (Finset.mem_filter.mp hq₀).2
            have hp_sub : p ⊆ insert v q₀ := by
              intro x hx
              simp only [p, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with hx | hx <;> simp [hx, huq₀]
            have hp_not_G : p ∉ G := fun hpG =>
              (Finset.mem_filter.mp (hLv_mem q₀ hq₀L)).2 p hpG hp_sub
            have hA_lt : A.card < 2 * t - 1 := by
              by_contra hge
              rw [not_lt] at hge
              apply hp_not_G
              exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, hp2⟩, hge⟩
            have hA_le : A.card ≤ 2 * t - 2 := by omega
            calc ((L v).filter (fun q => u ∈ q)).card
                = (((L v).filter (fun q => u ∈ q)).image (fun q => q.erase u)).card :=
                  (Finset.card_image_of_injOn hinj_er).symm
              _ ≤ (A.image (fun w => ({w} : Finset (Fin n)))).card := Finset.card_le_card himg_sub
              _ ≤ A.card := Finset.card_image_le
              _ ≤ 2 * t - 2 := hA_le
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      calc (L v).card
          ≤ (S.biUnion (fun u => (L v).filter (fun q => u ∈ q))).card := Finset.card_le_card hL_cover
        _ ≤ ∑ u ∈ S, ((L v).filter (fun q => u ∈ q)).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ S, (2 * t - 2) := Finset.sum_le_sum hdeg_le
        _ = S.card * (2 * t - 2) := by simp
        _ ≤ (2 * (t - 1)) * (2 * t - 2) := Nat.mul_le_mul_right _ hScard
        _ ≤ (2 * t) * (2 * t) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * t * t := by ring
    calc E₂.card
        ≤ (Finset.univ.biUnion (fun v => (L v).image (insert v))).card := Finset.card_le_card hE2_sub
      _ ≤ ∑ v : Fin n, ((L v).image (insert v)).card := Finset.card_biUnion_le
      _ ≤ ∑ v : Fin n, (L v).card := Finset.sum_le_sum (fun v _ => Finset.card_image_le)
      _ ≤ ∑ _v : Fin n, (4 * t * t) := Finset.sum_le_sum (fun v _ => hL_le v)
      _ = 4 * t * t * n := by simp; ring
  calc H'.card = E₁.card + E₂.card := hsplit
    _ ≤ 2 * t * t * n + 4 * t * t * n := Nat.add_le_add hE1 hE2
    _ = 6 * t * t * n := by ring

end OMA.P_arxiv_1906_06657_c3

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1906_06657_c3.main) := by
  intro hmain
  obtain ⟨m, H, hcard, ho, hlow⟩ := hmain 3 (Or.inl rfl)
  have hne : H.Nonempty := OMA.P_arxiv_1906_06657_c3.nonempty_of_lower_bound hlow
  obtain ⟨v, hv⟩ := OMA.P_arxiv_1906_06657_c3.exists_common_vertex_of_littleO hne ho
  have hlin := OMA.P_arxiv_1906_06657_c3.isLinear_of_littleO ho
  have ht : 1 ≤ H.card := Finset.card_pos.mpr hne
  have hbound : ∀ n : ℕ, m ≤ n → ex 3 n H ≤ 6 * H.card * H.card * n := by
    intro n hmn
    apply OMA.P_arxiv_1906_06657_c3.ex_le_of_forall_bound
    intro H' hunif hfree
    have hnofan : ¬ OMA.P_arxiv_1906_06657_c3.HasFan H.card H' := fun hfan =>
      hfree (OMA.P_arxiv_1906_06657_c3.containsCopy_of_hasFan hcard hv hlin hmn hfan)
    exact OMA.P_arxiv_1906_06657_c3.card_le_of_not_hasFan ht hunif hnofan
  obtain ⟨n₀, hn₀⟩ := hlow (1 / 2 : ℝ) (by norm_num)
  let C : ℕ := 6 * H.card * H.card
  let n : ℕ := max (max m (n₀ + 1)) ((C + 1) ^ 2)
  have hmn : m ≤ n := le_trans (le_max_left m (n₀ + 1)) (le_max_left _ _)
  have hn0 : n₀ < n := lt_of_lt_of_le (Nat.lt_succ_self n₀) (le_trans (le_max_right m (n₀ + 1)) (le_max_left _ _))
  have hnC : (C + 1) ^ 2 ≤ n := le_max_right _ _
  have h1 : (n : ℝ) ^ ((3 : ℝ) - 1 - (1 / 2 : ℝ)) < (ex 3 n H : ℝ) := hn₀ n hn0
  have h2 : (ex 3 n H : ℝ) ≤ (C : ℝ) * (n : ℝ) := by exact_mod_cast hbound n hmn
  have hlt : (n : ℝ) ^ ((3 : ℝ) / 2) < (C : ℝ) * (n : ℝ) := by
    have : (3 : ℝ) - 1 - (1 / 2 : ℝ) = (3 : ℝ) / 2 := by norm_num
    rw [← this]; linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < (C + 1) ^ 2 := by positivity
    exact_mod_cast lt_of_lt_of_le this hnC
  have hsq_lt : (n : ℝ) ^ 3 < ((C : ℝ) * (n : ℝ)) ^ 2 := by
    have hpow : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnpos)]
      norm_num
    rw [← hpow]
    exact pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt hnpos) _) (by norm_num)
  have hn_lt : (n : ℝ) < (C : ℝ) ^ 2 := by
    have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hnpos
    nlinarith
  have hn_ge : ((C : ℝ) + 1) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnC
  have hCnonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  nlinarith
