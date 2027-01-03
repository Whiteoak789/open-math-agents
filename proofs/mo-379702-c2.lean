import OMAStatements.S_mo_379702_c2
import Mathlib

namespace W10_mo379702

open NumberField

/-- A finite abelian group of squarefree order is cyclic. -/
theorem cyclic_of_squarefree (G : Type) [CommGroup G] [Fintype G]
    (h : Squarefree (Fintype.card G)) : IsCyclic G := by
  rw [IsCyclic.iff_exponent_eq_card, Nat.card_eq_fintype_card]
  apply Nat.dvd_antisymm Group.exponent_dvd_card
  have hne : Monoid.exponent G ≠ 0 := Monoid.exponent_ne_zero_of_finite
  rw [← Nat.prod_primeFactors_of_squarefree h, Nat.prod_primeFactors_dvd_iff hne]
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ Fintype.card G := Nat.dvd_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨hpp⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hpd
  have : p ∣ Monoid.exponent G := hg ▸ Monoid.order_dvd_exponent g
  exact Nat.mem_primeFactors.mpr ⟨hpp, this, hne⟩

theorem part1 (n : ℕ) [NeZero n] (h : Squarefree (classNumber (CyclotomicField n ℚ))) :
    IsCyclic (ClassGroup (𝓞 (CyclotomicField n ℚ))) :=
  cyclic_of_squarefree _ h

theorem pid_cyclic (n : ℕ) [NeZero n] (h : IsPrincipalIdealRing (𝓞 (CyclotomicField n ℚ))) :
    IsCyclic (ClassGroup (𝓞 (CyclotomicField n ℚ))) := by
  apply part1
  rw [classNumber_eq_one_iff.mpr h]
  exact squarefree_one

end W10_mo379702

theorem OMA.solution : type_of% @OMA.S_mo_379702_c2.main := by
  refine ⟨fun n _ h => W10_mo379702.part1 n h, ?_, ?_⟩
  · haveI : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
      CyclotomicField.isCyclotomicExtension 3 ℚ
    exact W10_mo379702.pid_cyclic 3
      (IsCyclotomicExtension.Rat.three_pid (CyclotomicField 3 ℚ))
  · haveI : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
      CyclotomicField.isCyclotomicExtension 5 ℚ
    exact W10_mo379702.pid_cyclic 5
      (IsCyclotomicExtension.Rat.five_pid (CyclotomicField 5 ℚ))
