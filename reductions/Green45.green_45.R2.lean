import FormalConjectures.GreensOpenProblems.«45»

namespace OMA.R_Green45_green_45_R2

def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ a : ℕ → ℕ, (∀ p : ℕ, p.Prime → a p < p) ∧
    ∀ m ∈ Finset.Icc 1 N,
      10 ≤ (Finset.Icc 1 N |>.filter fun p => p.Prime ∧ m % p = a p).card

def H2 : Prop :=
  ∀ (p r m : ℕ), r < p → m % p = r → r ≡ m [MOD p]

theorem main : H1 → H2 → type_of% @Green45.green_45 := by
  intro ⟨N₀, hN₀⟩ h2
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
  obtain ⟨a, ha_lt, ha_cov⟩ := hN₀ N hN
  refine ⟨a, fun m hm => le_trans (ha_cov m hm) ?_⟩
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, h2 p (a p) m (ha_lt p hp.2.1) hp.2.2⟩

end OMA.R_Green45_green_45_R2
