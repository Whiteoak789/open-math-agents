import OMAStatements.S_mo_385349_c2
import Mathlib

namespace MatchProof
open OMA.S_mo_385349_c2

lemma card_eq {n : ℕ} (M : Finset (Edge n)) : count true M + count false M = M.card := by
  have h := Finset.card_filter_add_card_filter_not (s := M) (fun e : Edge n => e.2.2 = true)
  simpa [count] using h

lemma weight_shift {n : ℕ} (w : Edge n → ℝ) (s : Bool → ℝ) (M : Finset (Edge n)) :
    weight (fun e => w e + s e.2.2) M
      = weight w M + (count true M * s true + count false M * s false) := by
  unfold weight count
  rw [Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not M (fun e : Edge n => e.2.2 = true)]
  congr 1
  · rw [Finset.sum_congr rfl (g := fun _ => s true)]
    · simp
    · intro e he; rw [(Finset.mem_filter.1 he).2]
  · rw [Finset.sum_congr rfl (g := fun _ => s false)]
    · simp
    · intro e he
      have := (Finset.mem_filter.1 he).2
      simp only [Bool.not_eq_true] at this
      rw [this]

lemma gw_le {n : ℕ} (G : Fin n → Fin n → Option Bool) (e : Edge n) : graphWeight G e ≤ 1 := by
  unfold graphWeight; split_ifs <;> norm_num

lemma weight_le {n : ℕ} (G : Fin n → Fin n → Option Bool) (M : Finset (Edge n)) :
    weight (graphWeight G) M ≤ M.card := by
  have := Finset.sum_le_sum (s := M) (fun e _ => gw_le G e)
  simpa [weight] using this

/-- The coloured perfect matching given by a permutation and a colouring of the left side. -/
def graphOf {n : ℕ} (σ : Fin n → Fin n) (c : Fin n → Bool) : Finset (Edge n) :=
  Finset.univ.image (fun x => (x, σ x, c x))

lemma graphOf_inj {n : ℕ} (σ : Fin n → Fin n) (c : Fin n → Bool) :
    Function.Injective (fun x => ((x, σ x, c x) : Edge n)) := fun x y h => (Prod.ext_iff.1 h).1

lemma weight_graphOf {n : ℕ} (w : Edge n → ℝ) (σ : Fin n → Fin n) (c : Fin n → Bool) :
    weight w (graphOf σ c) = ∑ x, w (x, σ x, c x) := by
  unfold weight graphOf
  exact Finset.sum_image (fun _ _ _ _ h => graphOf_inj σ c h)

lemma count_graphOf {n : ℕ} (σ : Fin n → Fin n) (c : Fin n → Bool) (d : Bool) :
    count d (graphOf σ c) = (Finset.univ.filter (fun x => c x = d)).card := by
  unfold count graphOf
  rw [Finset.filter_image, Finset.card_image_of_injective _ (graphOf_inj σ c)]

lemma card_graphOf {n : ℕ} (σ : Fin n → Fin n) (c : Fin n → Bool) : (graphOf σ c).card = n := by
  unfold graphOf
  rw [Finset.card_image_of_injective _ (graphOf_inj σ c)]; simp

lemma matching_graphOf {n : ℕ} (σ : Fin n → Fin n) (hσ : Function.Injective σ) (c : Fin n → Bool) :
    IsMatching (graphOf σ c) := by
  intro e he f hf hne
  simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at he hf
  obtain ⟨x, rfl⟩ := he
  obtain ⟨y, rfl⟩ := hf
  have hxy : x ≠ y := fun h => hne (by rw [h])
  exact ⟨hxy, fun h => hxy (hσ h)⟩

lemma of_matching {n : ℕ} (M : Finset (Edge n)) (hM : IsMatching M) (hc : M.card = n) :
    ∃ (σ : Equiv.Perm (Fin n)) (c : Fin n → Bool), M = graphOf σ c := by
  have hinj : Set.InjOn (fun e : Edge n => e.1) M := by
    intro e he f hf h
    by_contra hne
    exact (hM e he f hf hne).1 h
  have himg : M.image (fun e : Edge n => e.1) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hc]; simp
  have hex : ∀ x : Fin n, ∃ p : Fin n × Bool, (x, p.1, p.2) ∈ M := by
    intro x
    have : x ∈ M.image (fun e : Edge n => e.1) := by rw [himg]; simp
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 this
    exact ⟨e.2, he⟩
  choose p hp using hex
  have hσ : Function.Injective (fun x => (p x).1) := by
    intro x y h
    by_contra hne
    exact (hM _ (hp x) _ (hp y) (fun h' => hne (Prod.ext_iff.1 h').1)).2 h
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hσ), fun x => (p x).2, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    simp only [graphOf, Finset.mem_image, Finset.mem_univ, true_and] at he
    obtain ⟨x, rfl⟩ := he
    exact hp x
  · rw [card_graphOf, hc]

lemma part1 (n : ℕ) (G : Fin n → Fin n → Option Bool) (r : ℕ) (hr : r ≤ n) :
    (∃ σ : Equiv.Perm (Fin n), (∀ x, G x (σ x) ≠ none) ∧
          (Finset.univ.filter (fun x => G x (σ x) = some true)).card = r) ↔
        ∃ M, IsOptimal (graphWeight G) r (n - r) M ∧ weight (graphWeight G) M = n := by
  constructor
  · rintro ⟨σ, h1, h2⟩
    have hex : ∀ x, ∃ c, G x (σ x) = some c := fun x => Option.ne_none_iff_exists'.1 (h1 x)
    choose c hc using hex
    have hred : count true (graphOf σ c) = r := by
      rw [count_graphOf, ← h2]
      congr 1; ext x; simp [hc]
    have hcard := card_graphOf σ c
    have hsum := card_eq (graphOf σ c)
    have hw : weight (graphWeight G) (graphOf σ c) = n := by
      unfold weight graphOf
      rw [Finset.sum_image (fun x _ y _ h => graphOf_inj σ c h)]
      simp [graphWeight, hc]
    refine ⟨graphOf σ c, ⟨⟨matching_graphOf σ σ.injective c, hred, by omega⟩, ?_⟩, hw⟩
    intro N _ hN1 hN2
    have h3 := card_eq N
    have h4 : N.card = n := by omega
    have h5 := weight_le G N
    rw [hw]
    rwa [h4] at h5
  · rintro ⟨M, ⟨⟨hM, h1, h2⟩, -⟩, hw⟩
    have h3 := card_eq M
    have h4 : M.card = n := by omega
    obtain ⟨σ, c, rfl⟩ := of_matching M hM h4
    have hall : ∀ e ∈ graphOf σ c, graphWeight G e = 1 := by
      have := (Finset.sum_eq_sum_iff_of_le (s := graphOf σ c) (fun e _ => gw_le G e)).1 (by
        have : ∑ e ∈ graphOf (⇑σ) c, graphWeight G e = n := hw
        rw [this]; simp [h4])
      exact this
    have hG : ∀ x, G x (σ x) = some (c x) := by
      intro x
      have := hall (x, σ x, c x) (Finset.mem_image_of_mem _ (Finset.mem_univ x))
      unfold graphWeight at this
      by_contra hne
      simp [hne] at this
    refine ⟨σ, fun x => by simp [hG], ?_⟩
    rw [← h1, count_graphOf]
    congr 1; ext x; simp [hG]

lemma part2 (n : ℕ) (w : Edge n → ℝ) (s : Bool → ℝ) (M : Finset (Edge n))
    (h : IsShiftOptimal w s M) : IsOptimal w (count true M) (count false M) M := by
  refine ⟨⟨h.1, rfl, rfl⟩, ?_⟩
  intro N hN h1 h2
  have := h.2 N hN
  rw [weight_shift, weight_shift, h1, h2] at this
  linarith

/-- Weight 1 on the red diagonal and on the blue antidiagonal, 0 elsewhere. -/
def w0 (e : Edge 2) : ℝ := if (e.1 = e.2.1 ↔ e.2.2 = true) then 1 else 0

lemma w0_mixed (σ : Equiv.Perm (Fin 2)) (c : Fin 2 → Bool)
    (h1 : count true (graphOf σ c) = 1) : weight w0 (graphOf σ c) = 1 := by
  rw [count_graphOf] at h1
  unfold weight graphOf
  rw [Finset.sum_image (fun x _ y _ h => graphOf_inj σ c h)]
  rw [Fin.sum_univ_two]
  have hs : σ 0 ≠ σ 1 := fun h => by simpa using σ.injective h
  have h1' : (if c 0 = true then 1 else 0) + (if c 1 = true then 1 else 0) = 1 := by
    rw [Finset.card_filter, Fin.sum_univ_two] at h1; exact h1
  unfold w0
  generalize σ 0 = a at *
  generalize σ 1 = b at *
  generalize c 0 = u at *
  generalize c 1 = v at *
  fin_cases a <;> fin_cases b <;> cases u <;> cases v <;> simp_all

lemma w0_const (c : Bool) : ∃ N : Finset (Edge 2), IsMatching N ∧ count c N = 2 ∧ count (!c) N = 0 ∧
    weight w0 N = 2 := by
  cases c
  · refine ⟨graphOf (Equiv.swap (0 : Fin 2) 1) (fun _ => false),
      matching_graphOf _ (Equiv.injective _) _, by simp [count_graphOf], by simp [count_graphOf], ?_⟩
    rw [weight_graphOf, Fin.sum_univ_two]
    norm_num [w0]
  · refine ⟨graphOf id (fun _ => true),
      matching_graphOf _ Function.injective_id _, by simp [count_graphOf], by simp [count_graphOf], ?_⟩
    rw [weight_graphOf, Fin.sum_univ_two]
    norm_num [w0]

lemma mixed (M : Finset (Edge 2)) (hM : IsMatching M) (h1 : count true M = 1)
    (h2 : count false M = 1) : weight w0 M = 1 := by
  have h3 := card_eq M
  obtain ⟨σ, c, rfl⟩ := of_matching M hM (by omega)
  exact w0_mixed σ c h1

lemma part3 : ∃ w : Edge 2 → ℝ, (∃ M, IsOptimal w 1 1 M) ∧
      ∀ (s : Bool → ℝ) (M : Finset (Edge 2)), IsOptimal w 1 1 M → ¬ IsShiftOptimal w s M := by
  refine ⟨w0, ⟨graphOf id (fun x => decide (x = 0)), ?_⟩, ?_⟩
  · have hm : IsMatching (graphOf (id : Fin 2 → Fin 2) (fun x => decide (x = 0))) :=
      matching_graphOf _ Function.injective_id _
    have c1 : count true (graphOf (id : Fin 2 → Fin 2) (fun x => decide (x = 0))) = 1 := by
      rw [count_graphOf]; decide
    have c2 : count false (graphOf (id : Fin 2 → Fin 2) (fun x => decide (x = 0))) = 1 := by
      rw [count_graphOf]; decide
    refine ⟨⟨hm, c1, c2⟩, ?_⟩
    intro N hN h1 h2
    rw [mixed N hN h1 h2, mixed _ hm c1 c2]
  · rintro s M ⟨⟨hM, h1, h2⟩, -⟩ ⟨-, hs⟩
    obtain ⟨A, hA, a1, a2, a3⟩ := w0_const true
    obtain ⟨B, hB, b1, b2, b3⟩ := w0_const false
    have hA' := hs A hA
    have hB' := hs B hB
    simp only [Bool.not_true, Bool.not_false] at a2 b2
    rw [weight_shift, weight_shift, mixed M hM h1 h2, h1, h2] at hA' hB'
    rw [a1, a2, a3] at hA'
    rw [b1, b2, b3] at hB'
    push_cast at hA' hB'
    linarith

end MatchProof

theorem OMA.solution : type_of% @OMA.S_mo_385349_c2.main :=
  ⟨MatchProof.part1, MatchProof.part2, MatchProof.part3⟩
