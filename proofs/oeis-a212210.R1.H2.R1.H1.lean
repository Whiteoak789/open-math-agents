import OMAReductions.R_oeis_a212210_R1_H2_R1
import Mathlib

-- In 61 consecutive positions there are two complete blocks modulo 30
-- and one extra position. At most 17 of the 61 are coprime to 30.
private theorem windowBound (x : ℕ) (hx : 30 ≤ x) :
    Nat.primeCounting (x + 61) ≤ Nat.primeCounting x + 17 := by
  have wheel : ∀ r : Fin 30, Nat.count (fun j => (r.val + j).Coprime 30) 61 ≤ 17 := by
    decide +kernel
  unfold Nat.primeCounting Nat.primeCounting'
  rw [show x + 61 + 1 = x + 1 + 61 by omega, Nat.count_add Nat.Prime (x + 1) 61]
  apply Nat.add_le_add_left
  refine le_trans (Nat.count_mono_left ?_) (wheel ⟨(x + 1) % 30, Nat.mod_lt _ (by decide)⟩)
  intro j _ hp
  have h : (x + 1 + j).Coprime 30 := hp.coprime_iff_not_dvd.mpr fun hd =>
    (show ¬ (x + 1 + j ≤ 30) by omega) (Nat.le_of_dvd (by decide) hd)
  change ((x + 1) % 30 + j).Coprime 30
  rw [Nat.coprime_comm] at h ⊢
  unfold Nat.Coprime at h ⊢
  rw [Nat.gcd_rec 30, Nat.mod_add_mod]
  rw [Nat.gcd_rec 30] at h
  exact h

theorem OMA.solution : OMA.R_oeis_a212210_R1_H2_R1.H1 := by
  intro x y _ hxy hy
  subst y
  have h61 : Nat.primeCounting 61 = 18 := by decide +kernel
  have h := windowBound x (by omega)
  omega
