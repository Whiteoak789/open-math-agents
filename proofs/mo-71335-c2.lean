import OMAStatements.S_mo_71335_c2
-- Problem: mo-71335-c2
-- Upstream: open-math-agents statements/mo-71335-c2.lean (declaration OMA.S_mo_71335_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
mulBy m n is nsmulAddMonoidHom n on the cyclic group ZMod m. By IsAddCyclic.card_nsmulAddMonoidHom_ker the kernel has card gcd(m,n), and by index_nsmulAddMonoidHom_range the cokernel has card gcd(m,n). Kernel and cokernel are cyclic (subgroup, and surjective image of a cyclic group), so addEquivOfAddCyclicCardEq gives the isomorphisms with ZMod gcd(m,n). Nontriviality is 1 < card, i.e. gcd ≠ 1.
-/
namespace OMA.S_mo_71335_c2

theorem mulBy_eq (m n : ℕ) : mulBy m n = nsmulAddMonoidHom n := by
  ext x; simp [mulBy]

theorem sol_aux :
    ∀ m n : ℕ, 0 < m → 0 < n →
      Nonempty ((mulBy m n).ker ≃+ ZMod (Nat.gcd m n)) ∧
      Nonempty ((ZMod m ⧸ (mulBy m n).range) ≃+ ZMod (Nat.gcd m n)) ∧
      Nat.card (mulBy m n).ker = Nat.gcd m n ∧
      (Nontrivial (mulBy m n).ker ↔ ¬ Nat.Coprime m n) := by
  intro m n hm hn
  have : NeZero m := ⟨by omega⟩
  have : NeZero (Nat.gcd m n) := ⟨by have := Nat.gcd_pos_of_pos_left n hm; omega⟩
  have hk : Nat.card (mulBy m n).ker = Nat.gcd m n := by
    rw [mulBy_eq, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod]
  have hq : Nat.card (ZMod m ⧸ (mulBy m n).range) = Nat.gcd m n := by
    rw [← AddSubgroup.index, mulBy_eq, IsAddCyclic.index_nsmulAddMonoidHom_range, Nat.card_zmod]
  have : IsAddCyclic (ZMod m ⧸ (mulBy m n).range) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' _) (QuotientAddGroup.mk'_surjective _)
  refine ⟨⟨addEquivOfAddCyclicCardEq (by rw [hk, Nat.card_zmod])⟩,
    ⟨addEquivOfAddCyclicCardEq (by rw [hq, Nat.card_zmod])⟩, hk, ?_⟩
  rw [← Finite.one_lt_card_iff_nontrivial, hk, Nat.Coprime]
  have := Nat.gcd_pos_of_pos_left n hm
  omega

end OMA.S_mo_71335_c2

theorem OMA.solution : type_of% @OMA.S_mo_71335_c2.main := OMA.S_mo_71335_c2.sol_aux
