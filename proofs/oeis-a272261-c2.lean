import OMAStatements.S_oeis_a272261_c2

/-!
# A272261: proof

More generally, count injections f from an n-set to an (n+k)-set where every x has two forbidden
values and the forbidden pairs are disjoint. Call the count C(n,k). Dropping the restriction at one
point x gives (k+1) C(n-1,k+1) functions, and those with a forbidden value at x number 2 C(n-1,k).
So H(n,k) = k! C(n,k) satisfies H(0,k) = k! and H(n+1,k) = H(n,k+1) - 2 H(n,k); that is, H(n,k) is
the integral of t^k (t-2)^n e^(-t) over t > 0. Integration by parts becomes an identity proved by
induction, and three instances of it give the recurrence for n! a(n) = H(n,n).
-/

namespace OMA.P_oeis_a272261_c2

open Finset Function

def H : ℕ → ℕ → ℤ
  | 0, k => (k.factorial : ℤ)
  | n + 1, k => H n (k + 1) - 2 * H n k

lemma H_zero (k : ℕ) : H 0 k = (k.factorial : ℤ) := rfl
lemma H_succ (n k : ℕ) : H (n + 1) k = H n (k + 1) - 2 * H n k := rfl

lemma parts (n : ℕ) : ∀ k : ℕ,
    H (n + 1) (k + 1) = ((k : ℤ) + 1) * H (n + 1) k + ((n : ℤ) + 1) * H n (k + 1) := by
  induction n with
  | zero =>
    intro k
    simp only [H_succ, H_zero, Nat.factorial_succ]
    push_cast
    ring
  | succ n ih =>
    intro k
    have h1 := ih (k + 1)
    have h2 := H_succ n (k + 1)
    rw [H_succ (n + 1) (k + 1), H_succ (n + 1) k]
    push_cast at h1 ⊢
    linear_combination h1 - 2 * ih k - ((n : ℤ) + 1) * h2

lemma diag (n : ℕ) : H (n + 2) (n + 2) =
    2 * ((n : ℤ) + 2) * ((2 * (n : ℤ) + 3) * H (n + 1) (n + 1) + 2 * ((n : ℤ) + 1) * H n n) := by
  have e0 := parts n n
  have e1 := parts n (n + 1)
  have e2 := parts n (n + 2)
  rw [H_succ (n + 1) (n + 2)]
  simp only [H_succ n] at e0 e1 e2 ⊢
  push_cast at e0 e1 e2
  linear_combination e2 + (2 * (n : ℤ) + 2) * e1 - 2 * ((n : ℤ) + 2) * e0

open Classical in
noncomputable def good {β : Type} [Fintype β] {n : ℕ} (p : Fin n → Finset β) :
    Finset (Fin n → β) := univ.filter fun f => Injective f ∧ ∀ i, f i ∉ p i

open Classical in
lemma count (n : ℕ) : ∀ (k : ℕ) (β : Type) [Fintype β] (p : Fin n → Finset β),
    (∀ i, (p i).card = 2) → (∀ i j, i ≠ j → Disjoint (p i) (p j)) →
    Fintype.card β = n + k → ((good p).card : ℤ) * (k.factorial : ℤ) = H n k := by
  induction n with
  | zero =>
    intro k β _ p _ _ _
    have : good p = univ := by
      ext f
      simp [good, Function.injective_of_subsingleton]
    rw [this, H_zero]
    simp
  | succ n ih =>
    intro k β _ p hp hd hc
    set q : Fin n → Finset β := fun i => p i.succ with hq
    set A : Finset (Fin (n + 1) → β) :=
      univ.filter fun f => Injective f ∧ ∀ i : Fin n, f i.succ ∉ p i.succ with hA
    have hX := ih (k + 1) β q (fun i => hp _)
      (fun i j h => hd _ _ (fun h' => h (Fin.succ_injective _ h'))) (by omega)
    -- functions with no restriction at 0
    have hAcard : A.card = (good q).card * (k + 1) := by
      have hm : ∀ f ∈ A, Fin.tail f ∈ good q := by
        intro f hf
        simp only [hA, mem_filter, mem_univ, true_and] at hf
        simp only [good, mem_filter, mem_univ, true_and]
        exact ⟨hf.1.comp (Fin.succ_injective _), hf.2⟩
      rw [card_eq_sum_card_fiberwise hm, sum_const_nat]
      intro g hg
      simp only [good, mem_filter, mem_univ, true_and] at hg
      have : (A.filter fun f => Fin.tail f = g) =
          (univ \ univ.image g).image (fun y => (Fin.cons y g : Fin (n + 1) → β)) := by
        ext f
        simp only [hA, mem_filter, mem_univ, true_and, mem_image, mem_sdiff, not_exists]
        constructor
        · rintro ⟨⟨h1, _⟩, rfl⟩
          refine ⟨f 0, fun i hi => ?_, Fin.cons_self_tail f⟩
          exact absurd (h1 hi) (Fin.succ_ne_zero i)
        · rintro ⟨y, hy, rfl⟩
          refine ⟨⟨Fin.cons_injective_iff.2 ⟨?_, hg.1⟩, fun i => ?_⟩, Fin.tail_cons _ _⟩
          · rintro ⟨i, hi⟩
            exact hy i hi
          · rw [Fin.cons_succ]
            exact hg.2 i
      rw [this, card_image_of_injective _ (fun y z h => by
        have := congrFun h 0
        simpa using this), card_sdiff_of_subset (subset_univ _), card_image_of_injective _ hg.1]
      simp only [card_univ, Fintype.card_fin]
      omega
    -- functions with the forbidden value y at 0
    have hB : ∀ y ∈ p 0, (((A.filter fun f => f 0 = y).card : ℕ) : ℤ) * (k.factorial : ℤ)
        = H n k := by
      intro y hy
      have hny : ∀ i : Fin n, y ∉ p i.succ := fun i h =>
        (disjoint_left.1 (hd 0 i.succ (Fin.succ_ne_zero i).symm)) hy h
      have h := ih k {z : β // z ≠ y} (fun i => (p i.succ).subtype (fun z => z ≠ y)) ?_ ?_ ?_
      · rw [← h]
        congr 2
        symm
        refine card_bij (fun g _ => (Fin.cons y (fun i => (g i : β)) : Fin (n + 1) → β)) ?_ ?_ ?_
        · intro g hg
          simp only [good, mem_filter, mem_univ, true_and, mem_subtype] at hg
          simp only [hA, mem_filter, mem_univ, true_and]
          refine ⟨⟨Fin.cons_injective_iff.2 ⟨?_, Subtype.val_injective.comp hg.1⟩, fun i => ?_⟩, ?_⟩
          · rintro ⟨i, hi⟩
            exact (g i).2 hi
          · rw [Fin.cons_succ]
            exact hg.2 i
          · simp
        · intro g _ g' _ h
          funext i
          have := congrFun h i.succ
          simp only [Fin.cons_succ] at this
          exact Subtype.ext this
        · intro f hf
          simp only [hA, mem_filter, mem_univ, true_and] at hf
          obtain ⟨⟨h1, h2⟩, h3⟩ := hf
          refine ⟨fun i => ⟨f i.succ, fun h => ?_⟩, ?_, ?_⟩
          · exact absurd (h1 (h.trans h3.symm)) (Fin.succ_ne_zero i)
          · simp only [good, mem_filter, mem_univ, true_and, mem_subtype]
            refine ⟨fun i j hij => ?_, h2⟩
            exact Fin.succ_injective _ (h1 (congrArg Subtype.val hij))
          · funext i
            refine Fin.cases ?_ (fun i => ?_) i
            · simp [h3]
            · simp
      · intro i
        rw [card_subtype, filter_true_of_mem, hp]
        rintro z hz rfl
        exact hny i hz
      · intro i j hij
        rw [disjoint_left]
        intro z hz hz'
        rw [mem_subtype] at hz hz'
        exact disjoint_left.1 (hd i.succ j.succ (fun h' => hij (Fin.succ_injective _ h'))) hz hz'
      · rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hc]
        omega
    have hsplit : A.card = (good p).card + ∑ y ∈ p 0, (A.filter fun f => f 0 = y).card := by
      have h1 : (A.filter fun f => f 0 ∉ p 0) = good p := by
        ext f
        simp only [hA, good, mem_filter, mem_univ, true_and, Fin.forall_fin_succ]
        tauto
      have h2 : (A.filter fun f => f 0 ∈ p 0).card
          = ∑ y ∈ p 0, (A.filter fun f => f 0 = y).card := by
        have hm : ∀ f ∈ A.filter (fun f => f 0 ∈ p 0), (fun f : Fin (n + 1) → β => f 0) f ∈ p 0 :=
          fun f hf => (mem_filter.1 hf).2
        rw [card_eq_sum_card_fiberwise hm]
        refine sum_congr rfl fun y hy => ?_
        congr 1
        ext f
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨h, _⟩, h'⟩
          exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          exact ⟨⟨h, h' ▸ hy⟩, h'⟩
      have h3 := card_filter_add_card_filter_not (s := A) (fun f : Fin (n + 1) → β => f 0 ∈ p 0)
      rw [← h2, ← h1]
      omega
    have hsum : ((∑ y ∈ p 0, (A.filter fun f => f 0 = y).card : ℕ) : ℤ) * (k.factorial : ℤ)
        = 2 * H n k := by
      rw [Nat.cast_sum, sum_mul, sum_congr rfl hB, sum_const, hp]
      simp
    have h1 : (A.card : ℤ) = ((good q).card : ℤ) * ((k : ℤ) + 1) := by exact_mod_cast hAcard
    have h2 : (A.card : ℤ) = ((good p).card : ℤ)
        + ((∑ y ∈ p 0, (A.filter fun f => f 0 = y).card : ℕ) : ℤ) := by exact_mod_cast hsplit
    rw [Nat.factorial_succ] at hX
    push_cast at hX
    rw [H_succ]
    linear_combination hX - hsum + (k.factorial : ℤ) * (h1 - h2)

open S_oeis_a272261_c2 in
lemma a_eq (n : ℕ) : (a n : ℤ) * (n.factorial : ℤ) = H n n := by
  classical
  have h := count n n (Fin (2 * n))
    (fun x => {⟨x, by omega⟩, ⟨2 * n - 1 - x, by omega⟩}) ?_ ?_ (by simp; omega)
  · rw [← h]
    congr 2
    rw [a, ← Set.ncard_coe_finset]
    congr 1
    ext f
    simp only [good, Set.mem_ofPred_eq, coe_filter, mem_univ, true_and, mem_insert, mem_singleton,
      not_or, Fin.ext_iff]
    refine and_congr_right fun _ => forall_congr' fun x => ?_
    have := x.2
    have := (f x).2
    omega
  · intro x
    have := x.2
    rw [card_pair]
    simp only [ne_eq, Fin.ext_iff]
    omega
  · intro x y hxy
    have := x.2
    have := y.2
    have hne : (x : ℕ) ≠ y := fun h => hxy (Fin.ext h)
    rw [disjoint_left]
    intro z hz hz'
    simp only [mem_insert, mem_singleton, Fin.ext_iff] at hz hz'
    omega

end OMA.P_oeis_a272261_c2

open OMA.S_oeis_a272261_c2 OMA.P_oeis_a272261_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a272261_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 := a_eq m
  have h1 := a_eq (m + 1)
  have h2 := a_eq (m + 2)
  have hd := diag m
  rw [← h0, ← h1, ← h2] at hd
  simp only [Nat.factorial_succ] at hd
  push_cast at hd
  have hf : ((m : ℤ) + 1 + 1) * ((m : ℤ) + 1) * (m.factorial : ℤ) ≠ 0 := by positivity
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  apply mul_left_cancel₀ hf
  push_cast
  linear_combination hd
