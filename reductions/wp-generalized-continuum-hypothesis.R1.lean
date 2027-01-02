import OMAStatements.S_wp_generalized_continuum_hypothesis

-- Reduction wp-generalized-continuum-hypothesis.R1 of Does GCH imply $\diamondsuit(E^{\lambda^+}_{\operatorname{cf}(\lambda)})$ for every singular cardinal $\lambda$?
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_generalized_continuum_hypothesis_R1

open Cardinal Ordinal Set
open OMA.S_wp_generalized_continuum_hypothesis
universe u

/- Both questions concern a countable well-order T and a countable family
   S of functions on it. The order starts at o, and w ends the finite
   ordinals. Rows are read using the pairing p. The comparisons for s and
   c express successor cardinal and cofinality using only maps in S.
   The enumeration e lists the zero sets restricted to each infinite cut.

   Seek one row meeting a given unbounded zero set cofinally at one d.
   H1 uses the first w entries. H2 allows a union of initial segments
   indexed by the finite ordinals via a map in S. The lemma model_thin
   bounds that union below l. These are the two open assertions.

   To transfer, assume a failure of diamond at arbitrary universe size.
   Every row system then has an unbounded counterexample, with a bound
   witnessing failure at each proposed cut. Close a countable family
   under those witnesses and the witnesses for the order comparisons.
   Restriction gives one of the two countable problems, while retaining
   the counterexample to every candidate in the restricted family. -/

def H1 : Prop :=
  ∀ (T : Type) [LinearOrder T] [WellFoundedLT T] [Countable T]
    (S : Set (T → T)) (p : T → T → T) (o w : T) (s c : T → T),
    S.Countable → (∀ x, o ≤ x) → (∀ x : T, ∃ y, x < y) →
    (∃ n : ℕ → T, StrictMono n ∧ ∀ x, x < w ↔ ∃ i, n i = x) →
    (∀ a, (fun _ => a) ∈ S) → id ∈ S → s ∈ S → c ∈ S →
    (∃ i ∈ S, ∃ j ∈ S, ∀ a b, i (p a b) = a ∧ j (p a b) = b) →
    (∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S ∧ (fun x => p (f x) (g x)) ∈ S) →
    (∃ h ∈ S, ∀ a b x y, h (p (p a b) (p x y)) = if a < b then x else y) →
    (∀ f ∈ S, ∃ g ∈ S, ∀ x y, f (p x y) = o → g x ≤ y ∧ f (p x (g x)) = o) →
    (∀ f ∈ S, ∀ a, ∃ b, ∀ x < a, f x < b) →
    (∀ a b, a < s b ↔ ∃ f ∈ S, MapsTo f (Iio a) (Iio b) ∧ InjOn f (Iio a)) →
    (∀ a b, c a ≤ b ↔ ∃ f ∈ S, ∀ x < a, ∃ y < b, x ≤ f y ∧ f y < a) →
    (∃ e ∈ S, ∀ a ≥ w, ∀ f ∈ S, ∃ i < s a, ∀ x < a, f x = o ↔ e (p a (p i x)) = o) →
    ∀ l, (∀ x < l, s x ≤ l) → c l < l → w = c l →
    ∃ r ∈ S, ∀ Y ∈ S, (∀ b < s l, ∃ z < s l, b < z ∧ Y z = o) →
      ∃ d < s l, o < d ∧ c d = c l ∧
        ∀ b < d, ∃ i < w, b < r (p d i) ∧ r (p d i) < d ∧ Y (r (p d i)) = o

def H2 : Prop :=
  ∀ (T : Type) [LinearOrder T] [WellFoundedLT T] [Countable T]
    (S : Set (T → T)) (p : T → T → T) (o w : T) (s c : T → T),
    S.Countable → (∀ x, o ≤ x) → (∀ x : T, ∃ y, x < y) →
    (∃ n : ℕ → T, StrictMono n ∧ ∀ x, x < w ↔ ∃ i, n i = x) →
    (∀ a, (fun _ => a) ∈ S) → id ∈ S → s ∈ S → c ∈ S →
    (∃ i ∈ S, ∃ j ∈ S, ∀ a b, i (p a b) = a ∧ j (p a b) = b) →
    (∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S ∧ (fun x => p (f x) (g x)) ∈ S) →
    (∃ h ∈ S, ∀ a b x y, h (p (p a b) (p x y)) = if a < b then x else y) →
    (∀ f ∈ S, ∃ g ∈ S, ∀ x y, f (p x y) = o → g x ≤ y ∧ f (p x (g x)) = o) →
    (∀ f ∈ S, ∀ a, ∃ b, ∀ x < a, f x < b) →
    (∀ a b, a < s b ↔ ∃ f ∈ S, MapsTo f (Iio a) (Iio b) ∧ InjOn f (Iio a)) →
    (∀ a b, c a ≤ b ↔ ∃ f ∈ S, ∀ x < a, ∃ y < b, x ≤ f y ∧ f y < a) →
    (∃ e ∈ S, ∀ a ≥ w, ∀ f ∈ S, ∃ i < s a, ∀ x < a, f x = o ↔ e (p a (p i x)) = o) →
    ∀ l, (∀ x < l, s x ≤ l) → c l < l → w < c l →
    ∃ r ∈ S, ∀ Y ∈ S, (∀ b < s l, ∃ z < s l, b < z ∧ Y z = o) →
      ∃ d < s l, o < d ∧ c d = c l ∧
        ∃ g ∈ S, (∀ n < w, g n < l) ∧ ∀ b < d, ∃ n < w, ∃ i < g n, b < r (p d i) ∧ r (p d i) < d ∧ Y (r (p d i)) = o

lemma model_thin (h₁ : H1) (h₂ : H2) :
    ∀ (T : Type) [LinearOrder T] [WellFoundedLT T] [Countable T]
    (S : Set (T → T)) (p : T → T → T) (o w : T) (s c : T → T),
    S.Countable → (∀ x, o ≤ x) → (∀ x : T, ∃ y, x < y) →
    (∃ n : ℕ → T, StrictMono n ∧ ∀ x, x < w ↔ ∃ i, n i = x) →
    (∀ a, (fun _ => a) ∈ S) → id ∈ S → s ∈ S → c ∈ S →
    (∃ i ∈ S, ∃ j ∈ S, ∀ a b, i (p a b) = a ∧ j (p a b) = b) →
    (∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S ∧ (fun x => p (f x) (g x)) ∈ S) →
    (∃ h ∈ S, ∀ a b x y, h (p (p a b) (p x y)) = if a < b then x else y) →
    (∀ f ∈ S, ∃ g ∈ S, ∀ x y, f (p x y) = o → g x ≤ y ∧ f (p x (g x)) = o) →
    (∀ f ∈ S, ∀ a, ∃ b, ∀ x < a, f x < b) →
    (∀ a b, a < s b ↔ ∃ f ∈ S, MapsTo f (Iio a) (Iio b) ∧ InjOn f (Iio a)) →
    (∀ a b, c a ≤ b ↔ ∃ f ∈ S, ∀ x < a, ∃ y < b, x ≤ f y ∧ f y < a) →
    (∃ e ∈ S, ∀ a ≥ w, ∀ f ∈ S, ∃ i < s a, ∀ x < a, f x = o ↔ e (p a (p i x)) = o) →
    ∀ l, (∀ x < l, s x ≤ l) → c l < l → w ≤ c l →
    ∃ r ∈ S, ∀ Y ∈ S, (∀ b < s l, ∃ z < s l, b < z ∧ Y z = o) →
      ∃ d < s l, o < d ∧ c d = c l ∧
        ∃ a < l, ∀ b < d, ∃ i < a, b < r (p d i) ∧ r (p d i) < d ∧ Y (r (p d i)) = o := by
  intro T lin wf count S p o w s c hS h₀ hm hn hk hi hs hc hp hfg hif hmin hb hinj hcof he l hl hcl hw
  rcases hw.eq_or_lt with h | h
  · obtain ⟨r,hr,h⟩ := h₁ T S p o w s c hS h₀ hm hn hk hi hs hc hp hfg hif hmin hb hinj
      hcof he l hl hcl h
    refine ⟨r,hr, fun Y hy hu => ?_⟩
    obtain ⟨d,hd,hpos,heq,hits⟩ := h Y hy hu
    exact ⟨d,hd,hpos,heq,w,hw.trans_lt hcl,hits⟩
  · obtain ⟨r,hr,hits⟩ := h₂ T S p o w s c hS h₀ hm hn hk hi hs hc hp hfg hif hmin hb hinj
      hcof he l hl hcl h
    refine ⟨r,hr, fun Y hy hu => ?_⟩
    obtain ⟨d,hd,hpos,heq,g,hg,hgl,hgd⟩ := hits Y hy hu
    have bound : ∃ a < l, ∀ n < w, g n < a := by
      by_contra! hf
      apply h.not_ge
      apply (hcof l w).mpr
      refine ⟨g,hg,fun x hx => ?_⟩
      obtain ⟨n,hn,hxn⟩ := hf x hx
      exact ⟨n, hn, hxn, hgl n hn⟩
    obtain ⟨a,ha,hb⟩ := bound
    refine ⟨d,hd,hpos,heq,a,ha,fun b hbd => ?_⟩
    obtain ⟨n,hn,i,hii,hi⟩ := hgd b hbd
    exact ⟨i,hii.trans (hb n hn),hi⟩

-- Bound the information at each height by coding a matrix of λ columns.
lemma size_initial {l : Cardinal.{u}} (a : Iio (Order.succ l).ord) :
    #(Iio a.val) ≤ Cardinal.lift.{u+1} l := by
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le]
  exact Order.lt_succ_iff.mp (Cardinal.lt_ord.mp a.property)

lemma pair_inj {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) :
    Nonempty ((Iio l.ord × Iio l.ord) ↪ Iio l.ord) := by
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_Iio_ordinal, Cardinal.card_ord,
    ← Cardinal.lift_mul, Cardinal.mul_eq_self hl]

lemma bounded_enc {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hg : GCH.{u})
    (a : Iio (Order.succ l).ord) :
    Nonempty (Set (Iio l.ord × Iio a.val) ↪ Iio (Order.succ l).ord) := by
  apply (Cardinal.le_def _ _).mp
  rw [Cardinal.mk_set, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_Iio_ordinal l.ord,
    Cardinal.card_ord, Cardinal.mk_Iio_ordinal (Order.succ l).ord, Cardinal.card_ord]
  conv_rhs => rw [← hg l hl, Cardinal.lift_two_power]
  apply Cardinal.power_le_power_left two_ne_zero
  exact (mul_le_mul' (le_refl (Cardinal.lift.{u+1} l)) (size_initial a)).trans (by
    rw [← Cardinal.lift_mul, Cardinal.mul_eq_self hl])

lemma bound_succ {l : Cardinal.{u}} (hl : ℵ₀ ≤ l)
    {T : Type (u+1)} (ht : #T ≤ Cardinal.lift.{u+1} l)
    (f : T → Ordinal.{u}) (hf : ∀ i, f i < (Order.succ l).ord) :
    ∃ b < (Order.succ l).ord, ∀ i, f i < b := by
  have hlim := Cardinal.isSuccLimit_ord (hl.trans (Order.lt_succ l).le)
  let g := fun i => Order.succ (f i)
  have hk : (⨆ i, g i) < (Order.succ l).ord := by
    apply Ordinal.lift_iSup_lt_of_lt_cof _ (fun i => hlim.succ_lt (hf i))
    rw [← Ordinal.lift_cof, (Cardinal.isRegular_succ hl).cof_ord, Cardinal.lift_id'.{u,u+1}]
    exact ht.trans_lt (Cardinal.lift_lt.mpr (Order.lt_succ _))
  refine ⟨_, hk, fun i => (Order.lt_succ _).trans_le ?_⟩
  exact le_ciSup (show BddAbove (Set.range g) from
    ⟨_, by rintro _ ⟨j, rfl⟩; exact (hlim.succ_lt (hf j)).le⟩) i

-- Use an extra pairing coordinate to repeat each matrix arbitrarily high.
lemma decoder {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hg : GCH.{u}) :
    ∃ B : Ordinal.{u} → Iio l.ord → Set Ordinal.{u},
      ∀ (X : Iio l.ord → Set Ordinal.{u}) (a b : Iio (Order.succ l).ord),
      ∃ z < (Order.succ l).ord, b.val < z ∧ ∀ i, B z i = X i ∩ Iio a.val := by
  classical
  let K := Iio (Order.succ l).ord
  let J := Iio l.ord
  obtain ⟨p⟩ := pair_inj (hl.trans (Order.lt_succ l).le)
  let enc := fun a : K => Classical.choice (bounded_enc hl hg a)
  let row (a : K) (x : Set (J × Iio a.val)) (i : J) :=
    {y : Ordinal.{u} | ∃ h : y < a.val, (i, ⟨y,h⟩) ∈ x}
  let D (v : K × K) := Function.extend (enc v.1) (row v.1) (fun _ _ => ∅) v.2
  let F (v : K × K) := Function.extend p D (fun _ _ => ∅) v.1
  let G := Function.extend p F (fun _ _ => ∅)
  let B := Function.extend (fun x : K => x.val) G (fun _ _ => ∅)
  refine ⟨B, fun X a b => ?_⟩
  let T : Set (J × Iio a.val) := {v | v.2.val ∈ X v.1}
  let c := p (a, enc a T)
  have hu : ∃ t : K, b.val < (p (c,t)).val := by
    by_contra! h
    let b' : K := ⟨Order.succ b.val,
      (Cardinal.isSuccLimit_ord (hl.trans (Order.lt_succ l).le)).succ_lt b.property⟩
    let f : K → Iio b'.val := fun t => ⟨(p (c,t)).val, Order.lt_succ_iff.mpr (h t)⟩
    have hf : Function.Injective f := by
      intro t s he
      have heq : p (c,t) = p (c,s) := Subtype.ext (congrArg (fun x : Iio b'.val => x.val) he)
      exact congrArg Prod.snd (p.injective heq)
    have he := (Cardinal.mk_le_of_injective hf).trans (size_initial b')
    change #(Iio (Order.succ l).ord) ≤ _ at he
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord, Cardinal.lift_le] at he
    exact (Order.lt_succ l).not_ge he
  obtain ⟨t, ht⟩ := hu
  refine ⟨_, (p (c,t)).property, ht, fun i => ?_⟩
  have hv : Function.Injective (fun x : K => x.val) := Subtype.val_injective
  dsimp only [B, G, F, c, D]
  rw [hv.extend_apply, p.injective.extend_apply]
  dsimp only
  rw [p.injective.extend_apply]
  dsimp only
  rw [(enc a).injective.extend_apply]
  ext y
  exact ⟨fun ⟨hy, h⟩ => ⟨h, hy⟩, fun h => ⟨h.2, h.1⟩⟩

-- Make the gaps between chosen codes satisfy a prescribed relation.
lemma spaced {κ : Ordinal.{u}} (P : Ordinal.{u} → Prop)
    (R : Ordinal.{u} → Ordinal.{u} → Prop)
    (step : ∀ b < κ, ∃ z < κ, b < z ∧ P z ∧ ∀ y ≤ b, R y z) :
    ∃ Y ⊆ Iio κ, (∀ b < κ, ∃ z ∈ Y, b < z) ∧
      (∀ z ∈ Y, P z) ∧ ∀ y ∈ Y, ∀ z ∈ Y, y < z → R y z := by
  let S := {Y : Set Ordinal.{u} | Y ⊆ Iio κ ∧ (∀ z ∈ Y, P z) ∧
    ∀ y ∈ Y, ∀ z ∈ Y, y < z → R y z}
  have hc : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ s ∈ S, ∀ a ∈ c, a ⊆ s := by
    intro c hsub hchain
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun a ha => subset_sUnion_of_mem ha⟩
    · rintro x ⟨a, ha, hx⟩
      exact (hsub ha).1 hx
    · rintro z ⟨a, ha, hz⟩
      exact (hsub ha).2.1 z hz
    · rintro y ⟨a, ha, hy⟩ z ⟨b, hb, hz⟩ h
      rcases hchain.total ha hb with hab | hba
      · exact (hsub hb).2.2 y (hab hy) z hz h
      · exact (hsub ha).2.2 y hy z (hba hz) h
  obtain ⟨Y, hY, hmax⟩ := zorn_subset S hc
  refine ⟨Y, hY.1, ?_, hY.2⟩
  intro b hb
  by_contra! h
  obtain ⟨z, hz, hbz, hp, hr⟩ := step b hb
  have hi : insert z Y ∈ S := by
    refine ⟨insert_subset hz hY.1, forall_mem_insert.mpr ⟨hp, hY.2.1⟩, ?_⟩
    rintro a (rfl | ha) t (rfl | ht) hat
    · exact (lt_irrefl _ hat).elim
    · exact ((h _ ht).not_gt (hbz.trans hat)).elim
    · exact hr _ (h _ ha)
    · exact hY.2.2 a ha t ht hat
  exact hbz.not_ge (h z (hmax hi (subset_insert _ _) (mem_insert _ _)))

-- Each gap contains a point of every club and certifies all earlier bits.
lemma arranged {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hg : GCH.{u}) :
    ∃ B : Ordinal.{u} → Iio l.ord → Set Ordinal.{u},
      ∀ (X C : Iio l.ord → Set Ordinal.{u}),
      (∀ i, OMA.S_wp_generalized_continuum_hypothesis.IsClub (Order.succ l).ord (C i)) →
      ∃ Y ⊆ Iio (Order.succ l).ord,
        (∀ b < (Order.succ l).ord, ∃ z ∈ Y, b < z) ∧
        (∀ z ∈ Y, ∀ i, B z i ⊆ X i) ∧
        ∀ y ∈ Y, ∀ z ∈ Y, y < z → ∀ i,
          X i ∩ Iio y ⊆ B z i ∧ ∃ c ∈ C i, y < c ∧ c < z := by
  obtain ⟨B, hB⟩ := decoder hl hg
  refine ⟨B, fun X C hC => ?_⟩
  apply spaced
  intro b hb
  have hs := (Cardinal.isSuccLimit_ord (hl.trans (Order.lt_succ l).le)).succ_lt hb
  choose c hc hbc using fun i => (hC i).2.1 _ hs
  obtain ⟨d, hd, hcd⟩ := bound_succ hl
    (show #(Iio l.ord) ≤ Cardinal.lift.{u+1} l by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]) c (fun i => (hC i).1 (hc i))
  obtain ⟨z, hz, hdz, he⟩ := hB X ⟨b,hb⟩ ⟨max b d, max_lt hb hd⟩
  refine ⟨z, hz, (le_max_left b d).trans_lt hdz, fun i => ?_, fun y hy i => ?_⟩
  · rw [he]
    exact inter_subset_left
  · rw [he]
    exact ⟨fun _ hx => ⟨hx.1, lt_of_lt_of_le hx.2 hy⟩, c i, hc i,
      hy.trans_lt ((Order.lt_succ b).trans_le (hbc i)),
      (hcd i).trans ((le_max_right b d).trans_lt hdz)⟩

-- The i-th list entry predicts column i. If each fails, code all their failures at once.
lemma diamond_of_hits {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hg : GCH.{u})
    (A : Ordinal.{u} → Iio l.ord → Set Ordinal.{u})
    (hA : ∀ Y ⊆ Iio (Order.succ l).ord, (∀ b < (Order.succ l).ord, ∃ z ∈ Y, b < z) →
      ∃ δ ∈ cofEq (Order.succ l).ord l.ord.cof, δ ≠ 0 ∧
        ∃ i, A δ i ⊆ Y ∧ ∀ b < δ, ∃ z ∈ A δ i, b < z ∧ z < δ) :
    Diamond (Order.succ l).ord (cofEq (Order.succ l).ord l.ord.cof) := by
  classical
  let S := cofEq (Order.succ l).ord l.ord.cof
  obtain ⟨B, hB⟩ := arranged hl hg
  let F (i : Iio l.ord) (δ : Ordinal.{u}) := {x | x < δ ∧ ∃ z ∈ A δ i, x ∈ B z i}
  by_contra hn
  have bad : ∀ i, ∃ X C : Set Ordinal.{u}, OMA.S_wp_generalized_continuum_hypothesis.IsClub (Order.succ l).ord C ∧
      ∀ δ ∈ S, δ ∈ C → X ∩ Iio δ ≠ F i δ := by
    intro i
    by_contra! h
    apply hn
    refine ⟨F i, fun _ _ _ hx => hx.1, fun X _ => ⟨fun δ hδ => hδ.1.1, ?_⟩⟩
    intro C hC
    obtain ⟨δ, hδ, hc, he⟩ := h X C hC
    exact ⟨δ, ⟨hδ, he⟩, hc⟩
  choose X C hC hfail using bad
  obtain ⟨Y, hY, hu, hsub, hr⟩ := hB X C hC
  obtain ⟨δ, hδ, hnz, i, hAY, hcof⟩ := hA Y hY hu
  have hs : ∀ b < δ, ∃ y ∈ A δ i, b < y ∧ ∃ z ∈ A δ i, y < z ∧ z < δ := by
    intro b hb
    obtain ⟨y, hy, hby, hyd⟩ := hcof b hb
    exact ⟨y, hy, hby, hcof y hyd⟩
  have hc : δ ∈ C i := by
    apply (hC i).2.2 δ hδ.1 hnz
    intro b hb
    obtain ⟨y, hy, hby, z, hz, hyz, hzd⟩ := hs b hb
    obtain ⟨c, hci, hyc, hcz⟩ := (hr y (hAY hy) z (hAY hz) hyz i).2
    exact ⟨c, hci, hby.trans hyc, hcz.trans hzd⟩
  apply hfail i δ hδ hc
  ext x
  constructor
  · rintro ⟨hx, hxd⟩
    obtain ⟨y, hy, hxy, z, hz, hyz, _⟩ := hs x hxd
    exact ⟨hxd, z, hz, (hr y (hAY hy) z (hAY hz) hyz i).1 ⟨hx, hxy⟩⟩
  · rintro ⟨hxd, z, hz, hx⟩
    exact ⟨hsub z (hAY hz) i hx, hxd⟩

-- Below a singular cardinal, GCH gives at most λ subsets of each small set.
lemma list_subsets {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hs : l.ord.cof < l)
    (hg : GCH.{u}) (P : Set Ordinal.{u})
    (hp : ∃ m : Cardinal.{u}, m < l ∧ #P ≤ Cardinal.lift.{u+1} m) :
    ∃ D : Iio l.ord → Set Ordinal.{u}, ∀ Y : Set Ordinal.{u}, ∃ i, D i = P ∩ Y := by
  classical
  obtain ⟨m, hm, hpm⟩ := hp
  have hlt : ℵ₀ < l := by
    refine hl.lt_of_ne fun he => ?_
    subst l
    simp at hs
  have he : #(Set P) ≤ #(Iio l.ord) := by
    rw [Cardinal.mk_set, Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    have hm' := hpm.trans (Cardinal.lift_le.mpr (le_max_left m ℵ₀))
    refine (Cardinal.power_le_power_left two_ne_zero hm').trans ?_
    rw [← Cardinal.lift_two_power, Cardinal.lift_le, hg _ (le_max_right _ _)]
    exact Order.succ_le_of_lt (max_lt hm hlt)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp he
  let F (T : Set P) := Subtype.val '' T
  refine ⟨Function.extend e F (fun _ => ∅), fun Y => ⟨e {x | x.val ∈ Y}, ?_⟩⟩
  rw [e.injective.extend_apply]
  ext x
  exact ⟨by rintro ⟨⟨_, hx⟩, h, rfl⟩; exact ⟨hx, h⟩,
    fun h => ⟨⟨x,h.1⟩, h.2, rfl⟩⟩

-- Intersect each small set with the unknown cofinal set by trying all its subsets.
lemma diamond_of_cover {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hs : l.ord.cof < l)
    (hg : GCH.{u}) (P : Ordinal.{u} → Iio l.ord → Set Ordinal.{u})
    (hp : ∀ δ i, ∃ m : Cardinal.{u}, m < l ∧ #(P δ i) ≤ Cardinal.lift.{u+1} m)
    (hit : ∀ Y ⊆ Iio (Order.succ l).ord, (∀ b < (Order.succ l).ord, ∃ z ∈ Y, b < z) →
      ∃ δ ∈ cofEq (Order.succ l).ord l.ord.cof, δ ≠ 0 ∧
        ∃ i, ∀ b < δ, ∃ z ∈ P δ i ∩ Y, b < z ∧ z < δ) :
    Diamond (Order.succ l).ord (cofEq (Order.succ l).ord l.ord.cof) := by
  classical
  choose D hD using fun δ i => list_subsets hl hs hg _ (hp δ i)
  obtain ⟨p⟩ := pair_inj hl
  let A (δ : Ordinal.{u}) := Function.extend p (fun q => D δ q.1 q.2) (fun _ => ∅)
  apply diamond_of_hits hl hg A
  intro Y hy hu
  obtain ⟨δ, hd, hn, i, hi⟩ := hit Y hy hu
  obtain ⟨j, hj⟩ := hD δ i Y
  refine ⟨δ, hd, hn, p (i,j), ?_⟩
  unfold A
  rw [p.injective.extend_apply]
  dsimp only
  rw [hj]
  exact ⟨inter_subset_right, hi⟩

-- Close the countable set of functions under countably many binary operations.
lemma close_pair {X : Type (u+1)} (B : Set X) (O : Set (X → X → X))
    (hb : B.Countable) (ho : O.Countable) :
    ∃ U : Set X, U.Countable ∧ B ⊆ U ∧
      ∀ f ∈ O, ∀ a ∈ U, ∀ b ∈ U, f a b ∈ U := by
  let G : ℕ → Set X := Nat.rec B (fun _ A => A ∪ ⋃ f ∈ O, Set.image2 f A A)
  have hg (n : ℕ) : (G n).Countable := by
    induction n with
    | zero => exact hb
    | succ n ih => exact ih.union (ho.biUnion (fun f _ => ih.image2 ih f))
  have hm : Monotone G := monotone_nat_of_le_succ fun n => subset_union_left
  refine ⟨⋃ n, G n, countable_iUnion hg, subset_iUnion G 0, ?_⟩
  intro f hf a ha b hbb
  obtain ⟨n, hn⟩ := mem_iUnion.mp ha
  obtain ⟨m, hm'⟩ := mem_iUnion.mp hbb
  apply mem_iUnion.mpr
  refine ⟨max n m + 1, .inr (mem_iUnion₂.mpr ⟨f, hf, ?_⟩)⟩
  exact ⟨a, hm (le_max_left _ _) hn, b, hm (le_max_right _ _) hm', rfl⟩

-- Prepare tests that can be witnessed by functions of ordinals.
lemma global_pair :
    ∃ p : Ordinal.{u} → Ordinal.{u} → Ordinal.{u},
      ∃ i j : Ordinal.{u} → Ordinal.{u}, ∀ a b, i (p a b) = a ∧ j (p a b) = b := by
  classical
  have he : #(Ordinal.{u} × Ordinal.{u}) ≤ #Ordinal.{u} := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk _)]
  obtain ⟨p⟩ := (Cardinal.le_def _ _).mp he
  refine ⟨fun a b => p (a,b), Function.extend p Prod.fst (fun _ => 0),
    Function.extend p Prod.snd (fun _ => 0), fun a b => ?_⟩
  rw [p.injective.extend_apply, p.injective.extend_apply]
  exact ⟨rfl,rfl⟩

lemma inj_ord_test {a b : Ordinal.{u}} :
    a < (Order.succ b.card).ord ↔ ∃ f : Ordinal.{u} → Ordinal.{u},
      MapsTo f (Iio a) (Iio b) ∧ InjOn f (Iio a) := by
  classical
  have hc : a < (Order.succ b.card).ord ↔ #(Iio a) ≤ #(Iio b) := by
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le,
      Cardinal.lt_ord, Order.lt_succ_iff]
  rw [hc]
  constructor
  · intro h
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp h
    let g (x : Ordinal.{u}) := if hx : x < a then (e ⟨x,hx⟩).val else 0
    have eg (x) (hx : x ∈ Iio a) : g x = (e ⟨x,hx⟩).val := dif_pos hx
    refine ⟨g, fun x hx => ?_, ?_⟩
    · rw [eg x hx]
      exact (e _).property
    · intro x hx y hy hxy
      rw [eg x hx, eg y hy] at hxy
      exact congrArg (fun t : Iio a => t.val) (e.injective (Subtype.ext hxy))
  · rintro ⟨f,hf,hi⟩
    exact Cardinal.mk_le_of_injective (f := fun x : Iio a => (⟨f x.val, hf x.property⟩ : Iio b))
      (fun x y h => Subtype.ext (hi x.property y.property (congrArg Subtype.val h)))

lemma cof_ord_test {a b : Ordinal.{u}} :
    a.cof.ord ≤ b ↔ ∃ f : Ordinal.{u} → Ordinal.{u},
      ∀ x < a, ∃ y < b, x ≤ f y ∧ f y < a := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := Ordinal.exists_isFundamentalSeq (o := a) rfl
    let f (y : Ordinal.{u}) := if hy : y < a.cof.ord then (g ⟨y,hy⟩).val else 0
    refine ⟨f, fun x hx => ?_⟩
    obtain ⟨_, ⟨y,rfl⟩, hy⟩ := hg.isCofinal_range ⟨x,hx⟩
    refine ⟨y.val, lt_of_lt_of_le (show y.val < _ from y.property) h, ?_⟩
    have he : f y.val = (g y).val := dif_pos y.property
    rw [he]
    exact ⟨hy,(g y).property⟩
  · rintro ⟨f,hf⟩
    by_contra! h
    have ha : 0 < a := by
      by_contra! h'
      have hz := le_antisymm h' zero_le
      subst a
      simp at h
    let g := fun i : Iio b => if f i.val < a then f i.val else 0
    have hlt : (⨆ i, g i + 1) < a := by
      apply Ordinal.lift_iSup_add_one_lt_of_lt_cof
      · rw [← Ordinal.lift_cof, Cardinal.lift_id'.{u,u+1}, Cardinal.mk_Iio_ordinal, Cardinal.lift_lt]
        exact Cardinal.lt_ord.mp h
      · intro i
        unfold g
        split <;> assumption
    obtain ⟨y,hy,hxy,hfy⟩ := hf _ hlt
    have he : g ⟨y,hy⟩ = f y := if_pos hfy
    exact (Ordinal.lt_iSup_add_one g ⟨y,hy⟩).not_ge (hxy.trans_eq he.symm)

-- Use values at zero to obtain the countable well-order. Composition keeps it closed.
lemma ordinal_hull (B : Set (Ordinal.{u} → Ordinal.{u}))
    (U : Set ((Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}))
    (P : Set (Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Ordinal.{u}))
    (p : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (hb : B.Countable) (hu : U.Countable) (hp : P.Countable) :
    ∃ (T : Type) (_ : LinearOrder T) (v : T ↪o Ordinal.{u})
      (M : Set (Ordinal.{u} → Ordinal.{u})),
      Countable T ∧ M.Countable ∧ B ⊆ M ∧ (0 : Ordinal.{u}) ∈ range v ∧
      (∀ a, (fun _ => v a) ∈ M) ∧
      (∀ f ∈ M, ∀ x, f (v x) ∈ range v) ∧
      (∀ f ∈ M, ∀ g ∈ M, f ∘ g ∈ M ∧ (fun x => p (f x) (g x)) ∈ M) ∧
      (∀ u ∈ U, ∀ f ∈ M, u f ∈ M) ∧
      (∀ q ∈ P, ∀ a b, q (v a) (v b) ∈ M) := by
  classical
  let F := Ordinal.{u} → Ordinal.{u}
  let O : Set (F → F → F) :=
    insert (fun f g => f ∘ g) (insert (fun f g x => p (f x) (g x))
    (insert (fun f _ _ => f 0)
    (((fun e f _ => e f) '' U) ∪ ((fun q f g => q (f 0) (g 0)) '' P))))
  have ho : O.Countable := (((hu.image _).union (hp.image _)).insert _ |>.insert _ |>.insert _)
  obtain ⟨M, hm, hB, hO⟩ := close_pair (insert id B) O (hb.insert _) ho
  let A := (fun f : F => f 0) '' M
  have ha : A.Countable := hm.image _
  let : Countable A := ha.to_subtype
  let : Small.{0} A := Countable.toSmall A
  let T := Shrink.{0} A
  let e := (equivShrink.{0} A).symm
  let w : T → Ordinal.{u} := fun x => (e x).val
  have wi : Function.Injective w := Subtype.val_injective.comp e.injective
  let : LinearOrder T := LinearOrder.lift' w wi
  let v : T ↪o Ordinal.{u} := ⟨⟨w,wi⟩, Iff.rfl⟩
  have hv (a : T) : v a ∈ A := (e a).property
  have hav : A ⊆ range v := by
    intro x hx
    exact ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hid : id ∈ M := hB (mem_insert _ _)
  refine ⟨T, inferInstance, v, M, e.injective.countable, hm,
    fun _ h => hB (.inr h), hav ⟨id,hid,rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨f,hf,he⟩ := hv a
    rw [← he]
    exact hO _ (.inr (.inr (.inl rfl))) f hf id hid
  · intro f hf x
    obtain ⟨g,hg,he⟩ := hv x
    exact hav ⟨f ∘ g, hO _ (.inl rfl) f hf g hg, congrArg f he⟩
  · intro f hf g hg
    exact ⟨hO _ (.inl rfl) f hf g hg, hO _ (.inr (.inl rfl)) f hf g hg⟩
  · intro u h f hf
    exact hO _ (.inr (.inr (.inr (.inl ⟨u,h,rfl⟩)))) f hf id hid
  · intro q h a b
    obtain ⟨f,hf,he⟩ := hv a
    obtain ⟨g,hg,he'⟩ := hv b
    rw [← he, ← he']
    exact hO _ (.inr (.inr (.inr (.inr ⟨q,h,rfl⟩)))) f hf g hg

-- Keep both the maps and counterexamples to proposed maps in the restricted family.
lemma injection_tests :
    ∃ (E : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
      (X Y : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u} → Ordinal.{u}),
    (∀ a b, a < (Order.succ b.card).ord →
      MapsTo (E a b) (Iio a) (Iio b) ∧ InjOn (E a b) (Iio a)) ∧
    ∀ f a b, ¬ a < (Order.succ b.card).ord →
      X f a b < a ∧ Y f a b < a ∧
        (b ≤ f (X f a b) ∨ X f a b ≠ Y f a b ∧ f (X f a b) = f (Y f a b)) := by
  classical
  choose! E he using fun (a b : Ordinal.{u}) (h : a < (Order.succ b.card).ord) =>
    inj_ord_test.mp h
  have ne (f : Ordinal.{u} → Ordinal.{u}) (a b : Ordinal.{u})
      (h : ¬ a < (Order.succ b.card).ord) :
      ∃ x y, x < a ∧ y < a ∧ (b ≤ f x ∨ x ≠ y ∧ f x = f y) := by
    by_contra! hn
    apply h
    apply inj_ord_test.mpr
    refine ⟨f, fun x hx => (hn x x hx hx).1, ?_⟩
    intro x hx y hy hxy
    by_contra hne
    exact (hn x y hx hy).2 hne hxy
  choose! X Y hn using ne
  exact ⟨E, X, Y, he, hn⟩

lemma cofinal_tests :
    ∃ (E W : Ordinal.{u} → Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
      (X : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u} → Ordinal.{u}),
    (∀ a b, a.cof.ord ≤ b → ∀ x < a, W a b x < b ∧ x ≤ E a b (W a b x) ∧
      E a b (W a b x) < a) ∧
    ∀ f a b, ¬ a.cof.ord ≤ b → X f a b < a ∧
      ∀ y < b, X f a b ≤ f y → a ≤ f y := by
  classical
  choose! E he using fun (a b : Ordinal.{u}) (h : a.cof.ord ≤ b) => cof_ord_test.mp h
  choose! W hw using he
  have neg (f : Ordinal.{u} → Ordinal.{u}) (a b : Ordinal.{u}) (h : ¬ a.cof.ord ≤ b) :
      ∃ x < a, ∀ y < b, x ≤ f y → a ≤ f y := by
    by_contra! hn
    exact h (cof_ord_test.mpr ⟨f,hn⟩)
  choose! X hx using neg
  exact ⟨E,W,X,hw,hx⟩

lemma enumerate_all (hg : GCH.{u}) (p : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (i j : Ordinal.{u} → Ordinal.{u}) (hp : ∀ a b, i (p a b) = a ∧ j (p a b) = b) :
    ∃ (e : Ordinal.{u} → Ordinal.{u}) (ind : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u}),
      ∀ f a, Ordinal.omega0 ≤ a → ind f a < (Order.succ a.card).ord ∧
        ∀ x < a, f x = 0 ↔ e (p a (p (ind f a) x)) = 0 := by
  classical
  have enc (a : Ordinal.{u}) (ha : Ordinal.omega0 ≤ a) :
      Nonempty (Set (Iio a) ↪ Iio (Order.succ a.card).ord) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_set, Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.card_ord,
      ← Cardinal.lift_two_power, hg _ (Ordinal.aleph0_le_card.mpr ha)]
  have de (a : Ordinal.{u}) (ha : Ordinal.omega0 ≤ a) :
      ∃ D : Ordinal.{u} → Set Ordinal.{u}, ∀ f : Ordinal.{u} → Ordinal.{u},
        ∃ z < (Order.succ a.card).ord, ∀ x < a, f x = 0 ↔ x ∈ D z := by
    obtain ⟨q⟩ := enc a ha
    let k := fun T => (q T).val
    have hk : Function.Injective k := fun _ _ h => q.injective (Subtype.ext h)
    refine ⟨Function.extend k (fun T => Subtype.val '' T) (fun _ => ∅), fun f => ?_⟩
    let T : Set (Iio a) := {x | f x.val = 0}
    refine ⟨k T, (q T).property, fun x hx => ?_⟩
    rw [hk.extend_apply]
    exact ⟨fun h => ⟨⟨x,hx⟩,h,rfl⟩, by rintro ⟨b,hb,rfl⟩; exact hb⟩
  choose! D hd using de
  choose! ind hi using fun f a ha => hd a ha f
  let e (x : Ordinal.{u}) := if j (j x) ∈ D (i x) (i (j x)) then (0 : Ordinal.{u}) else 1
  refine ⟨e,ind,fun f a ha => ⟨(hi f a ha).1, fun x hx => ?_⟩⟩
  simp [e, (hp _ _).1, (hp _ _).2, (hi f a ha).2 x hx]

-- A failed row supplies a bound for every initial segment of its index set.
lemma counterdata {l : Cardinal.{u}} (hl : ℵ₀ ≤ l) (hs : l.ord.cof < l)
    (hg : GCH.{u}) (p : Ordinal.{u} → Ordinal.{u} → Ordinal.{u})
    (hn : ¬ Diamond (Order.succ l).ord (cofEq (Order.succ l).ord l.ord.cof)) :
    ∃ (Y up : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u})
      (cut : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u} → Ordinal.{u}),
    (∀ r b, b < (Order.succ l).ord → up r b < (Order.succ l).ord ∧
      b < up r b ∧ Y r (up r b) = 0) ∧
    ∀ r d a, d < (Order.succ l).ord → 0 < d → d.cof = l.ord.cof → a < l.ord →
      cut r d a < d ∧ ∀ i < a, cut r d a < r (p d i) → r (p d i) < d →
        Y r (r (p d i)) ≠ 0 := by
  classical
  let κ := (Order.succ l).ord
  have aux (r : Ordinal.{u} → Ordinal.{u}) :
      ∃ Y : Set Ordinal.{u}, (∀ b < κ, ∃ z < κ, b < z ∧ z ∈ Y) ∧
        ∀ d a, d < κ → 0 < d → d.cof = l.ord.cof → a < l.ord →
          ∃ b < d, ∀ i < a, b < r (p d i) → r (p d i) < d → r (p d i) ∉ Y := by
    by_contra! h
    let P (d : Ordinal.{u}) (a : Iio l.ord) := range fun i : Iio a.val => r (p d i.val)
    apply hn
    apply diamond_of_cover hl hs hg P
    · intro d a
      exact ⟨a.val.card, Cardinal.lt_ord.mp a.property,
        Cardinal.mk_range_le.trans_eq (Cardinal.mk_Iio_ordinal _)⟩
    intro Y hy hu
    have hco (b) (hb : b < κ) : ∃ z < κ, b < z ∧ z ∈ Y := by
      obtain ⟨z, hz, hbz⟩ := hu b hb
      exact ⟨z, hy hz, hbz, hz⟩
    obtain ⟨d,a,hd,hpos,hcf,ha,hh⟩ := h Y hco
    refine ⟨d, ⟨hd,hcf⟩, hpos.ne', ⟨a,ha⟩, fun b hb => ?_⟩
    obtain ⟨i,hi,hbi,hid,hiy⟩ := hh b hb
    exact ⟨_, ⟨⟨⟨i,hi⟩,rfl⟩,hiy⟩, hbi,hid⟩
  choose A hA hcut using aux
  choose! up hu using hA
  choose! cut hc using hcut
  refine ⟨fun r x => if x ∈ A r then 0 else 1, up, cut, ?_, ?_⟩
  · intro r b h
    exact ⟨(hu r b h).1, (hu r b h).2.1, if_pos (hu r b h).2.2⟩
  · intro r d a hd hpos hcf ha
    obtain ⟨hb,hh⟩ := hc r d a hd hpos hcf ha
    exact ⟨hb, fun i hi hbi hid => by simp [hh i hi hbi hid]⟩

-- Minimum and boundedness witnesses for the restricted family.
lemma ordinal_minimum (p : Ordinal.{u} → Ordinal.{u} → Ordinal.{u}) :
    ∃ m : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u},
      ∀ f x y, f (p x y) = 0 → m f x ≤ y ∧ f (p x (m f x)) = 0 := by
  classical
  let A := fun (f : Ordinal.{u} → Ordinal.{u}) x => {y | f (p x y) = 0}
  exact ⟨fun f x => sInf (A f x), fun f x y h =>
    ⟨csInf_le' (s := A f x) h, csInf_mem (show (A f x).Nonempty from ⟨y,h⟩)⟩⟩

lemma ordinal_bounds :
    ∃ b : (Ordinal.{u} → Ordinal.{u}) → Ordinal.{u} → Ordinal.{u},
      ∀ f a, ∀ x < a, f x < b f a := by
  exact ⟨fun f a => ⨆ x : Iio a, f x.val + 1,
    fun f a x hx => Ordinal.lt_iSup_add_one (fun y : Iio a => f y.val) ⟨x,hx⟩⟩

-- Reflect a failure into a countable well-order of ordinary type size.

set_option maxHeartbeats 3000000 in
lemma transfer (h₁ : H1) (h₂ : H2) (hg : GCH.{u}) (l : Cardinal.{u})
    (hl : ℵ₀ ≤ l) (hs : l.ord.cof < l) :
    Diamond (Order.succ l).ord (cofEq (Order.succ l).ord l.ord.cof) := by
  classical
  by_contra hn
  obtain ⟨p, i, j, hp⟩ := global_pair.{u}
  obtain ⟨Y, up, cut, hup, hcut⟩ := counterdata hl hs hg p hn
  obtain ⟨E, X, Z, he, hXZ⟩ := injection_tests.{u}
  obtain ⟨D, W, R, hw, hR⟩ := cofinal_tests.{u}
  obtain ⟨e, enc, hen⟩ := enumerate_all hg p i j hp
  obtain ⟨μ,hμ⟩ := ordinal_minimum p
  obtain ⟨bd,hbd⟩ := ordinal_bounds.{u}
  let O := Ordinal.{u}
  let F := O → O
  let sc (x : O) := (Order.succ x.card).ord
  let cf (x : O) := x.cof.ord
  let br (x : O) := if i (i x) < j (i x) then i (j x) else j (j x)
  let lift2 (m : F → O → O → O) := fun f x => m f (i x) (j x)
  let L : F := fun _ => l.ord
  let Om : F := fun _ => Ordinal.omega0
  let B : Set F := {id, i, j, sc, cf, br, e, Order.succ, L, Om}
  let U : Set (F → F) := {Y, up, lift2 cut, lift2 X, lift2 Z, lift2 R, μ, bd, enc}
  let P : Set (O → O → F) := {E,D,W}
  obtain ⟨T, lin, v, M, hct, hmCount, hB, hzero, hconst, hv, hcp, hU, hP⟩ :=
    ordinal_hull B U P p (by simp [B]) (by simp [U]) (by simp [P])
  have hWF : WellFoundedLT T := ⟨Subrelation.wf (fun h => v.lt_iff_lt.mpr h) (InvImage.wf v wellFounded_lt)⟩
  have hid : id ∈ M := hB (by simp [B])
  have hpair (a b : T) : p (v a) (v b) ∈ range v :=
    hv _ (hcp _ (hconst a) _ (hconst b)).2 a
  choose q hq using hpair
  have hv2 (m : F → O → O → O) (hm : lift2 m ∈ U)
      (f) (hf : f ∈ M) (a b : T) : m f (v a) (v b) ∈ range v := by
    have ht := hv _ (hU _ hm f hf) (q a b)
    simpa only [lift2,hq,(hp _ _).1,(hp _ _).2] using ht
  let S : Set (T → T) := {g | ∃ f ∈ M, ∀ x, v (g x) = f (v x)}
  have res (f) (hf : f ∈ M) : ∃ g ∈ S, ∀ x, v (g x) = f (v x) := by
    choose g h using hv f hf
    exact ⟨g, ⟨f,hf,h⟩, h⟩
  have hSmall : S.Countable := by
    let : Countable M := hmCount.to_subtype
    choose g hg hvg using fun f : M => res f.val f.property
    apply (Set.countable_range g).mono
    rintro f ⟨F',hf,hvf⟩
    exact ⟨⟨F',hf⟩, funext fun x => v.injective
      ((hvg ⟨F',hf⟩ x).trans (hvf x).symm)⟩
  obtain ⟨o,ho⟩ := hzero
  obtain ⟨w,hw0⟩ : Ordinal.omega0 ∈ range v :=
    hv Om (hB (by simp [B])) o
  obtain ⟨a,ha⟩ : l.ord ∈ range v := hv L (hB (by simp [B])) o
  obtain ⟨s,hss,vs⟩ := res sc (hB (by simp [B]))
  obtain ⟨c,hcs,vc⟩ := res cf (hB (by simp [B]))
  have succM : Order.succ ∈ M := hB (by simp [B])
  have hnat (n : ℕ) : (n : Ordinal.{u}) ∈ range v := by
    induction n with
    | zero => simpa using (show (0 : O) ∈ range v from ⟨o,ho⟩)
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih
      have h := hv _ succM x
      rw [hx] at h
      simpa using h
  choose N hN using hnat
  have hL : ∀ x < a, s x ≤ a := by
    intro x hx
    have hx' := (v.lt_iff_lt.mpr hx).trans_eq ha
    rw [← v.le_iff_le, vs, ha, show sc (v x) = (Order.succ (v x).card).ord from rfl, Cardinal.ord_le_ord]
    exact Order.succ_le_of_lt (Cardinal.lt_ord.mp hx')
  have hcl : c a < a := by
    rw [← v.lt_iff_lt, vc, ha]
    exact Cardinal.ord_lt_ord.mpr hs
  have hwc : w ≤ c a := by
    rw [← v.le_iff_le, hw0, vc, ha]
    have h := Ordinal.aleph0_le_cof_iff.mpr
      (Ordinal.one_lt_cof_iff.mpr (Cardinal.isSuccLimit_ord hl))
    simpa [cf] using Cardinal.ord_le_ord.mpr h

  have hbase : ∀ x, o ≤ x := fun x => v.le_iff_le.mp (by rw [ho]; exact zero_le)
  have hmax : ∀ x : T, ∃ y, x < y := by
    intro x
    obtain ⟨y,hy⟩ := hv _ succM x
    exact ⟨y, v.lt_iff_lt.mp ((Order.lt_succ _).trans_eq hy.symm)⟩
  have hω : ∃ n : ℕ → T, StrictMono n ∧ ∀ x, x < w ↔ ∃ k, n k = x := by
    refine ⟨N, fun m n h => v.lt_iff_lt.mp ?_, fun x => ?_⟩
    · rw [hN,hN]
      exact_mod_cast h
    · rw [← v.lt_iff_lt, hw0, Ordinal.lt_omega0]
      exact ⟨fun ⟨k,h⟩ => ⟨k, v.injective ((hN k).trans h.symm)⟩,
        by rintro ⟨k,rfl⟩; exact ⟨k,hN k⟩⟩
  have hpq : ∃ i' ∈ S, ∃ j' ∈ S, ∀ x y, i' (q x y) = x ∧ j' (q x y) = y := by
    obtain ⟨i',hi',vi⟩ := res i (hB (by simp [B]))
    obtain ⟨j',hj',vj⟩ := res j (hB (by simp [B]))
    refine ⟨i',hi',j',hj',fun x y => ⟨v.injective ?_,v.injective ?_⟩⟩
    · rw [vi,hq,(hp _ _).1]
    · rw [vj,hq,(hp _ _).2]
  have hfg : ∀ f ∈ S, ∀ g ∈ S, f ∘ g ∈ S ∧ (fun x => q (f x) (g x)) ∈ S := by
    rintro f ⟨F',hf,vf⟩ g ⟨G,hg',vg⟩
    obtain ⟨h₁',h₂'⟩ := hcp _ hf _ hg'
    exact ⟨⟨_,h₁',fun x => by simp only [Function.comp_apply,vf,vg]⟩,
      ⟨_,h₂',fun x => by simp only [hq,vf,vg]⟩⟩
  have hbranch : ∃ h ∈ S, ∀ a b x y, h (q (q a b) (q x y)) = if a < b then x else y := by
    obtain ⟨g,hg',vg⟩ := res br (hB (by simp [B]))
    refine ⟨g,hg',fun b d x y => v.injective ?_⟩
    simp only [vg, hq, br, (hp _ _).1, (hp _ _).2, v.lt_iff_lt, apply_ite v]
  have hmin : ∀ f ∈ S, ∃ g ∈ S, ∀ x y, f (q x y) = o → g x ≤ y ∧ f (q x (g x)) = o := by
    rintro f ⟨f',hf',vf⟩
    obtain ⟨g,hg',vg⟩ := res (μ f') (hU μ (by simp [U]) _ hf')
    refine ⟨g,hg',fun x y h => ?_⟩
    have heq := congrArg v h
    rw [vf,hq,ho] at heq
    have hf := hμ f' _ _ heq
    refine ⟨v.le_iff_le.mp ?_,v.injective ?_⟩
    · rw [vg]
      exact hf.1
    · rw [vf,hq,vg,ho]
      exact hf.2
  have hbounds : ∀ f ∈ S, ∀ x, ∃ b, ∀ y < x, f y < b := by
    rintro f ⟨f',hf',vf⟩ x
    obtain ⟨b,hb⟩ := hv _ (hU bd (by simp [U]) _ hf') x
    refine ⟨b, fun y hy => v.lt_iff_lt.mp ?_⟩
    rw [vf,hb]
    exact hbd _ _ _ (v.lt_iff_lt.mpr hy)

  have hinj : ∀ x y, x < s y ↔ ∃ f ∈ S, MapsTo f (Iio x) (Iio y) ∧ InjOn f (Iio x) := by
    intro x y
    rw [← v.lt_iff_lt,vs]
    constructor
    · intro h
      obtain ⟨g,hg',vg⟩ := res _ (hP E (by simp [P]) x y)
      obtain ⟨hme,hie⟩ := he _ _ h
      refine ⟨g,hg',?_,?_⟩
      · intro z hz
        apply v.lt_iff_lt.mp
        rw [vg]
        exact hme (v.lt_iff_lt.mpr hz)
      · intro z hz t ht heq
        apply v.injective
        apply hie (v.lt_iff_lt.mpr hz) (v.lt_iff_lt.mpr ht)
        rw [← vg, ← vg, heq]
    · rintro ⟨g, ⟨f,hf,vg⟩, hm, hi⟩
      by_contra h
      obtain ⟨z,hz⟩ := hv2 X (by simp [U]) f hf x y
      obtain ⟨t,ht⟩ := hv2 Z (by simp [U]) f hf x y
      have hall := hXZ f _ _ h
      rw [← hz, ← ht, ← vg, ← vg] at hall
      obtain ⟨hz',ht',hbad⟩ := hall
      have hz'' := v.lt_iff_lt.mp hz'
      rcases hbad with hbad | ⟨hne,heq⟩
      · exact hbad.not_gt (v.lt_iff_lt.mpr (hm hz''))
      · exact hne (congrArg v (hi hz'' (v.lt_iff_lt.mp ht') (v.injective heq)))
  have hcof : ∀ x y, c x ≤ y ↔ ∃ f ∈ S, ∀ b < x, ∃ z < y, b ≤ f z ∧ f z < x := by
    intro x y
    rw [← v.le_iff_le,vc]
    constructor
    · intro h
      obtain ⟨g,hg',vg⟩ := res _ (hP D (by simp [P]) x y)
      refine ⟨g,hg',fun b hb => ?_⟩
      obtain ⟨z,hz⟩ := hv _ (hP W (by simp [P]) x y) b
      have hall := hw _ _ h _ (v.lt_iff_lt.mpr hb)
      rw [← hz, ← vg] at hall
      exact ⟨z,v.lt_iff_lt.mp hall.1,v.le_iff_le.mp hall.2.1,v.lt_iff_lt.mp hall.2.2⟩
    · rintro ⟨g, ⟨f,hf,vg⟩, h⟩
      by_contra h'
      obtain ⟨b,hb⟩ := hv2 R (by simp [U]) f hf x y
      have hall := hR f _ _ h'
      rw [← hb] at hall
      obtain ⟨z,hz,hbz,hzx⟩ := h b (v.lt_iff_lt.mp hall.1)
      have hz' := v.lt_iff_lt.mpr hzx
      have hbz' := v.le_iff_le.mpr hbz
      rw [vg] at hz' hbz'
      exact hz'.not_ge (hall.2 _ (v.lt_iff_lt.mpr hz) hbz')
  have hec : ∃ e' ∈ S, ∀ x ≥ w, ∀ g ∈ S, ∃ k < s x, ∀ z < x,
      g z = o ↔ e' (q x (q k z)) = o := by
    obtain ⟨e',he',ve⟩ := res e (hB (by simp [B]))
    refine ⟨e',he',?_⟩
    rintro x hx g ⟨f,hf,vg⟩
    obtain ⟨k,hk⟩ := hv _ (hU enc (by simp [U]) _ hf) x
    have hh := hen f (v x) (by rw [← hw0]; exact v.le_iff_le.mpr hx)
    refine ⟨k,v.lt_iff_lt.mp ?_, fun z hz => ?_⟩
    · rw [hk,vs]
      exact hh.1
    · rw [← v.injective.eq_iff, ← v.injective.eq_iff (a := e' (q x (q k z))),
        vg,ve,hq,hq,hk,ho]
      exact hh.2 _ (v.lt_iff_lt.mpr hz)

  have hidS : id ∈ S := ⟨id,hid,fun _ => rfl⟩
  have constS (x : T) : (fun _ => x) ∈ S := ⟨_,hconst x,fun _ => rfl⟩
  obtain ⟨r, ⟨f,hf,vr⟩, hr⟩ := model_thin h₁ h₂ T S q o w s c hSmall hbase hmax hω constS
    hidS hss hcs hpq hfg hbranch hmin hbounds hinj hcof hec a hL hcl hwc
  have hsa : v (s a) = (Order.succ l).ord := by rw [vs, ha]; simp [sc]
  obtain ⟨y,hy,vy⟩ := res _ (hU Y (by simp [U]) f hf)
  have huy : ∀ b < s a, ∃ z < s a, b < z ∧ y z = o := by
    intro b hb
    obtain ⟨z,hz⟩ := hv _ (hU up (by simp [U]) f hf) b
    obtain ⟨hz',hbz,hyz⟩ := hup f _ ((v.lt_iff_lt.mpr hb).trans_eq hsa)
    refine ⟨z,v.lt_iff_lt.mp ?_,v.lt_iff_lt.mp ?_,v.injective ?_⟩
    · rw [hz,hsa]
      exact hz'
    · rw [hz]
      exact hbz
    · rw [vy, hz, ho]
      exact hyz
  obtain ⟨d,hd,hpos,hcf,t,ht,hit⟩ := hr y hy huy
  have hcf' : (v d).cof = l.ord.cof := by
    have eq := congrArg v hcf
    rw [vc,vc,ha] at eq
    exact Cardinal.ord_injective eq
  have hpos' : 0 < v d := by rw [← ho]; exact v.lt_iff_lt.mpr hpos
  have hn' := hcut f _ _ ((v.lt_iff_lt.mpr hd).trans_eq hsa) hpos' hcf'
    ((v.lt_iff_lt.mpr ht).trans_eq ha)
  obtain ⟨b,hb⟩ := hv2 cut (by simp [U]) f hf d t
  rw [← hb] at hn'
  obtain ⟨z,hz,hbz,hzd,hyz⟩ := hit b (v.lt_iff_lt.mp hn'.1)
  have hbz' := v.lt_iff_lt.mpr hbz
  have hzd' := v.lt_iff_lt.mpr hzd
  have hyz' := congrArg v hyz
  rw [vy,ho] at hyz'
  rw [vr,hq] at hbz' hzd' hyz'
  exact hn'.2 _ (v.lt_iff_lt.mpr hz) hbz' hzd' hyz'

theorem main : H1 → H2 → type_of% @OMA.S_wp_generalized_continuum_hypothesis.main := by
  exact transfer

end OMA.R_wp_generalized_continuum_hypothesis_R1
