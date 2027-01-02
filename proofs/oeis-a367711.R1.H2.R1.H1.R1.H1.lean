import OMAReductions.R_oeis_a367711_R1_H2_R1_H1_R1
import Mathlib

private theorem next_eq (l : List ℕ) (s m : ℕ) (hs : OMA.S_oeis_a367711.sopfr (l.headD 0) = s)
    (h1 : 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s)
    (h2 : ∀ j < m, ¬ (0 < j ∧ j ∉ l ∧ 1 < Nat.gcd j s)) : OMA.S_oeis_a367711.next l = m := by
  unfold OMA.S_oeis_a367711.next
  rw [hs]
  have hne : {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m s}.Nonempty := ⟨m, h1⟩
  refine le_antisymm (Nat.sInf_le h1) ?_
  by_contra hc
  exact h2 _ (by omega) (Nat.sInf_mem hne)

private theorem n1 : OMA.S_oeis_a367711.next [2] = 4 :=
  next_eq _ 2 4 (by simp [OMA.S_oeis_a367711.sopfr]) (by decide) (by decide)

private theorem n2 : OMA.S_oeis_a367711.next [4, 2] = 6 :=
  next_eq _ 4 6 (by
    have h := (Nat.primeFactorsList_unique (n := 4) (l := [2, 2]) (by norm_num) (by
      intro p hp; simp at hp; subst hp; norm_num)).sum_eq
    exact h.symm) (by decide) (by decide)

private theorem n3 : OMA.S_oeis_a367711.next [6, 4, 2] = 5 :=
  next_eq _ 5 5 (by
    have h := (Nat.primeFactorsList_unique (n := 6) (l := [2, 3]) (by norm_num) (by
      intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num)).sum_eq
    exact h.symm) (by decide) (by decide)

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R1_H1_R1.H1 := by
  intro n _ _ h h4
  subst h4
  have e : OMA.S_oeis_a367711.a 4 = 5 := by
    have h3 : OMA.S_oeis_a367711.terms 3 = [5, 6, 4, 2] := by
      simp only [OMA.S_oeis_a367711.terms, n1, n2, n3]
    simp only [OMA.S_oeis_a367711.a]
    rw [show OMA.S_oeis_a367711.terms 4 = OMA.S_oeis_a367711.next (OMA.S_oeis_a367711.terms 3) ::
      OMA.S_oeis_a367711.terms 3 from rfl, h3]
    rfl
  omega
