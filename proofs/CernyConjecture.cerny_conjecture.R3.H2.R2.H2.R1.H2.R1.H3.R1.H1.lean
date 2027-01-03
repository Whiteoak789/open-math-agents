import OMAReductions.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H3_R1

theorem OMA.solution :
    OMA.R_CernyConjecture_cerny_conjecture_R3_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  intro Q _ _ g A h
  classical
  let pairs : Finset (Finset Q) := (Finset.univ : Finset Q).powersetCard 2
  let chooseF : Finset Q → (Q → Q) := fun P =>
    if hp : P.card = 2 then Classical.choose (h P hp) else id
  refine ⟨pairs.image chooseF, ?_, ?_, ?_⟩
  · exact le_trans Finset.card_image_le (by simp [pairs])
  · intro f hf
    rcases Finset.mem_image.mp hf with ⟨P, hP, rfl⟩
    have hp : P.card = 2 := (Finset.mem_powersetCard.mp hP).2
    simpa [chooseF, hp] using (Classical.choose_spec (h P hp)).1
  · intro P hp
    have hP : P ∈ pairs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hp⟩
    refine ⟨chooseF P, Finset.mem_image_of_mem chooseF hP, ?_⟩
    have hspec := Classical.choose_spec (h P hp)
    have h1 : g P ≤ g (P.image (chooseF P)) + 1 := by
      simpa [chooseF, hp] using hspec.1 P
    have h2 : g (P.image (chooseF P)) < g P := by
      simpa [chooseF, hp] using hspec.2
    omega
