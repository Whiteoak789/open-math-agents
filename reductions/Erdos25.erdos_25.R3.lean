import FormalConjectures.ErdosProblems.«25»

namespace OMA.R_Erdos25_erdos_25_R3

def H1 : Prop :=
  ∀ (seq_n seq_r : ℕ → ℕ), (∀ i, 0 < seq_n i) → StrictMono seq_n → (∀ i, seq_r i < seq_n i) →
    ∃ d, Set.HasLogDensity { x : ℕ | ∀ i, x < seq_n i ∨ x % seq_n i ≠ seq_r i } d

def H2 : Prop :=
  ∀ (m : ℕ) (a : ℤ), 0 < m →
    ∃ r : ℕ, r < m ∧ ∀ x : ℕ, ((x : ℤ) ≡ a [ZMOD (m : ℤ)]) ↔ x % m = r

theorem main : H1 → H2 → type_of% @Erdos25.erdos_25 := by
  intro h1 h2 seq_n seq_a hpos hmono
  have hex : ∀ i, ∃ r : ℕ, r < seq_n i ∧ ∀ x : ℕ, ((x : ℤ) ≡ seq_a i [ZMOD (seq_n i : ℤ)]) ↔ x % seq_n i = r :=
    fun i => h2 (seq_n i) (seq_a i) (hpos i)
  let seq_r : ℕ → ℕ := fun i => Classical.choose (hex i)
  have hr_lt : ∀ i, seq_r i < seq_n i := fun i => (Classical.choose_spec (hex i)).1
  have hr_iff : ∀ i x : ℕ, ((x : ℤ) ≡ seq_a i [ZMOD (seq_n i : ℤ)]) ↔ x % seq_n i = seq_r i :=
    fun i => (Classical.choose_spec (hex i)).2
  obtain ⟨d, hd⟩ := h1 seq_n seq_r hpos hmono hr_lt
  refine ⟨d, ?_⟩
  have hset : { x : ℕ | ∀ i, (x : ℤ) < seq_n i ∨ ¬((x : ℤ) ≡ seq_a i [ZMOD seq_n i]) } =
      { x : ℕ | ∀ i, x < seq_n i ∨ x % seq_n i ≠ seq_r i } := by
    ext x
    simp only [Set.mem_setOf_eq, Int.ofNat_lt, hr_iff]
  rwa [hset]

end OMA.R_Erdos25_erdos_25_R3
