import OMAStatements.S_arxiv_2606_17366_c2
import Mathlib

namespace KnotCloud
open OMA.S_arxiv_2606_17366_c2

lemma ne0 {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (h1 : 0 < k) (h2 : k < 4) : (k : ZMod n) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h; have := Nat.le_of_dvd h1 h; omega

lemma allv {n : ℕ} [NeZero n] (P : ZMod n → Prop) (h0 : P 0) (hs : ∀ i, P i → P (i + 1)) (i : ZMod n) : P i := by
  have : ∀ k : ℕ, P (k : ZMod n) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih => push_cast; exact hs _ ih
  simpa using this i.val

section
variable {E : Type} [MetricSpace E] {n : ℕ} [NeZero n] (hn : 4 ≤ n) {r : ℝ} {p : ZMod n → E}
  (hp : WellSampled p r)
include hn hp

lemma tri (i j k : ZMod n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ¬ (dist (p i) (p j) ≤ r ∧ dist (p j) (p k) ≤ r ∧ dist (p i) (p k) ≤ r) := by
  rintro ⟨a, b, c⟩
  rw [hp.2 _ _ hij] at a
  rw [hp.2 _ _ hjk] at b
  rw [hp.2 _ _ hik] at c
  have h1 := ne0 hn 1 (by norm_num) (by norm_num)
  have h3 := ne0 hn 3 (by norm_num) (by norm_num)
  push_cast at h1 h3
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  · exact h1 (by linear_combination c - a - b)
  · exact h3 (by linear_combination -a - b - c)
  · exact hik (by linear_combination b - a)
  · exact hik (by linear_combination b - a)
  · exact hik (by linear_combination a - b)
  · exact hik (by linear_combination a - b)
  · exact h3 (by linear_combination -a - b - c)
  · exact h1 (by linear_combination c - a - b)

lemma sum2 (c : ZMod n → ZMod n → ZMod 2) (hd : ∀ i, c i i = 0)
    (hs : ∀ i j, r < dist (p i) (p j) → c i j = 0) (i : ZMod n) :
    ∑ j, c i j = c i (i + 1) + c i (i - 1) := by
  have h2 := ne0 hn 2 (by norm_num) (by norm_num)
  push_cast at h2
  refine Fintype.sum_eq_add _ _ (fun h => h2 (by linear_combination h)) fun j hj => ?_
  by_cases e : i = j
  · subst e; exact hd i
  · refine hs i j (not_le.1 fun h => ?_)
    rcases (hp.2 i j e).1 h with h | h
    · exact hj.1 h
    · exact hj.2 (by rw [h]; ring)

lemma chain_cycle : IsRipsCycle p r (polygonChain n) := by
  have h1 := ne0 hn 1 (by norm_num) (by norm_num)
  push_cast at h1
  have hd : ∀ i : ZMod n, polygonChain n i i = 0 := fun i => if_neg (by simpa using h1)
  have hs : ∀ i j, r < dist (p i) (p j) → polygonChain n i j = 0 := by
    intro i j h
    refine if_neg fun h' => ?_
    have : i ≠ j := by
      rintro rfl; simp at h'; exact h1 h'
    exact absurd ((hp.2 i j this).2 h') (not_le.2 h)
  refine ⟨fun i j => by simp only [polygonChain, or_comm], hd, hs, fun i => ?_⟩
  rw [sum2 hn hp _ hd hs]
  simp [polygonChain]; rfl

lemma cycles (c : ZMod n → ZMod n → ZMod 2) : IsRipsCycle p r c ↔ c = 0 ∨ c = polygonChain n := by
  constructor
  · rintro ⟨hsym, hd, hs, hc⟩
    have step : ∀ i, c (i + 1) (i + 1 + 1) = c i (i + 1) := by
      intro i
      have := hc (i + 1)
      rw [sum2 hn hp c hd hs, add_sub_cancel_right, hsym (i + 1) i] at this
      generalize c (i + 1) (i + 1 + 1) = u at *
      generalize c i (i + 1) = v at *
      revert u v; decide
    have con : ∀ i, c i (i + 1) = c 0 (0 + 1) :=
      allv _ rfl fun i hi => (step i).trans hi
    have ent : ∀ i j, c i j = if j = i + 1 ∨ i = j + 1 then c 0 (0 + 1) else 0 := by
      intro i j
      split_ifs with h
      · rcases h with rfl | rfl
        · exact con i
        · rw [hsym]; exact con j
      · by_cases e : i = j
        · subst e; exact hd i
        · exact hs i j (not_le.1 fun h' => h ((hp.2 i j e).1 h'))
    have : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases this (c 0 (0 + 1)) with h | h
    · left; funext i j; rw [ent, h]; simp
    · right; funext i j; rw [ent, h]; rfl
  · rintro (rfl | rfl)
    · exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => by simp⟩
    · exact chain_cycle hn hp

lemma unique (q : ZMod n → E) (hq : WellSampled q r) (hr : Set.range q = Set.range p) :
    (∃ a, ∀ i, q i = p (a + i)) ∨ ∃ a, ∀ i, q i = p (a - i) := by
  have h1 := ne0 hn 1 (by norm_num) (by norm_num)
  have h2 := ne0 hn 2 (by norm_num) (by norm_num)
  push_cast at h1 h2
  have ex : ∀ i, ∃ j, p j = q i := fun i => by
    have : q i ∈ Set.range p := hr ▸ Set.mem_range_self i
    exact this
  choose σ hσ using ex
  have inj : Function.Injective σ := fun i j h => hq.1 (by rw [← hσ i, ← hσ j, h])
  have adj : ∀ i, σ (i + 1) = σ i + 1 ∨ σ i = σ (i + 1) + 1 := by
    intro i
    have hi : i ≠ i + 1 := fun h => h1 (by linear_combination -h)
    have := (hq.2 i (i + 1) hi).2 (Or.inl rfl)
    rw [← hσ i, ← hσ (i + 1)] at this
    exact (hp.2 _ _ (fun h => hi (inj h))).1 this
  have nb : ∀ i, σ (i + 1 + 1) ≠ σ i := fun i h => h2 (by linear_combination inj h)
  rcases adj 0 with h | h
  · left
    have A : ∀ i, σ (i + 1) = σ i + 1 := allv _ h fun i hi => by
      rcases adj (i + 1) with h' | h'
      · exact h'
      · exact absurd (by linear_combination hi - h') (nb i)
    refine ⟨σ 0, fun i => ?_⟩
    rw [← hσ i]
    congr 1
    exact allv (fun i => σ i = σ 0 + i) (by simp) (fun i hi => by rw [A, hi]; ring) i
  · right
    have A : ∀ i, σ i = σ (i + 1) + 1 := allv _ h fun i hi => by
      rcases adj (i + 1) with h' | h'
      · exact absurd (by linear_combination h' - hi) (nb i)
      · exact h'
    refine ⟨σ 0, fun i => ?_⟩
    rw [← hσ i]
    congr 1
    exact allv (fun i => σ i = σ 0 - i) (by simp) (fun i hi => by linear_combination hi - A i) i

end
end KnotCloud

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_17366_c2.main := by
  intro E _ n _ hn r p hp
  refine ⟨⟨KnotCloud.tri hn hp, ?_, KnotCloud.cycles hn hp⟩, KnotCloud.unique hn hp, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) (0 + 1)
    simp [OMA.S_arxiv_2606_17366_c2.polygonChain] at this
  · intro K h1 h2 q hq hr
    rcases KnotCloud.unique hn hp q hq hr with ⟨a, ha⟩ | ⟨a, ha⟩
    · rw [show q = fun i => p (a + i) from funext ha]; exact h1 p a
    · rw [show q = fun i => (fun j => p (a + j)) (-i) from funext fun i => by rw [ha, sub_eq_add_neg],
        h2 (fun j => p (a + j))]
      exact h1 p a
