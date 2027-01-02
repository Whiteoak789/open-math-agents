import OMAStatements.S_mo_221804_c2
-- Problem: mo-221804-c2
-- Upstream: open-math-agents statements/mo-221804-c2.lean (declaration OMA.S_mo_221804_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Part 1: if c = a + b with a in chart0 and b in chart1 d then c vanishes on d < i < 0; conversely split c = c.filter (0 <= .) + c.filter (. < 0). H0 k d equals Finsupp.supported on Set.Icc 0 d, so its finrank is card (Icc 0 d) = (d+1).toNat. For H1, the restriction map (Z ->0 k) -> (Set.Ioo d 0 -> k) is surjective (sum of singles) with kernel chart0 + chart1 d by part 1, so H1 is isomorphic to functions on Ioo d 0, of dimension (-d-1).toNat. The last two parts follow by omega and ring.
-/
namespace OMA.S_mo_221804_c2

theorem mem_sup_iff (k : Type*) [Field k] (d : ℤ) (c : ℤ →₀ k) :
    c ∈ chart0 k ⊔ chart1 k d ↔ ∀ i : ℤ, d < i → i < 0 → c i = 0 := by
  constructor
  · intro hc i hdi hi0
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
    simp [ha i hi0, hb i hdi]
  · intro h
    refine Submodule.mem_sup.mpr ⟨c.filter (fun i => 0 ≤ i), ?_, c.filter (fun i => ¬ 0 ≤ i), ?_,
      Finsupp.filter_add_filter_not _ _⟩
    · intro i hi
      simp [not_le.mpr hi]
    · intro i hi
      simp only [Finsupp.filter_apply]
      split_ifs with h0 <;> first | rfl | exact h i hi (by omega)

theorem H0_eq (k : Type*) [Field k] (d : ℤ) :
    H0 k d = Finsupp.supported k k (Set.Icc (0 : ℤ) d) := by
  ext a
  rw [Finsupp.mem_supported]
  constructor
  · rintro ⟨h0, h1⟩ i hi
    have hi' : a i ≠ 0 := Finsupp.mem_support_iff.mp hi
    constructor
    · by_contra h; exact hi' (h0 i (not_le.mp h))
    · by_contra h; exact hi' (h1 i (not_le.mp h))
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · by_contra hne
      exact absurd (h (Finsupp.mem_support_iff.mpr hne)).1 (not_le.mpr hi)
    · by_contra hne
      exact absurd (h (Finsupp.mem_support_iff.mpr hne)).2 (not_le.mpr hi)

theorem finrank_H0 (k : Type*) [Field k] (d : ℤ) :
    Module.finrank k (H0 k d) = (d + 1).toNat := by
  rw [H0_eq]
  rw [(Finsupp.supportedEquivFinsupp (M := k) (R := k) (Set.Icc (0 : ℤ) d)).finrank_eq,
    Module.finrank_finsupp_self, Fintype.card_Icc, Int.card_Icc]
  congr 1; ring

/-- restriction to the gap `(d, 0)` -/
noncomputable def res (k : Type*) [Field k] (d : ℤ) : (ℤ →₀ k) →ₗ[k] (Set.Ioo d 0 → k) :=
  LinearMap.pi (fun i => Finsupp.lapply (i : ℤ))

theorem res_surj (k : Type*) [Field k] (d : ℤ) : Function.Surjective (res k d) := by
  intro g
  classical
  refine ⟨∑ i : Set.Ioo d 0, Finsupp.single (i : ℤ) (g i), ?_⟩
  funext j
  simp only [res, LinearMap.pi_apply, Finsupp.lapply_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; exact hb (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ j) h

theorem ker_res (k : Type*) [Field k] (d : ℤ) :
    LinearMap.ker (res k d) = chart0 k ⊔ chart1 k d := by
  ext c
  rw [LinearMap.mem_ker, mem_sup_iff]
  constructor
  · intro h i hdi hi0
    have := congrFun h ⟨i, hdi, hi0⟩
    simpa [res] using this
  · intro h
    funext i
    simpa [res] using h i i.2.1 i.2.2

theorem finrank_H1 (k : Type*) [Field k] (d : ℤ) :
    Module.finrank k (H1 k d) = (-d - 1).toNat := by
  have e := (res k d).quotKerEquivOfSurjective (res_surj k d)
  rw [ker_res] at e
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_Ioo, Int.card_Ioo]
  congr 1; ring

theorem sol_aux :
    ∀ (k : Type*) [Field k] (d : ℤ),
      (∀ c : ℤ →₀ k, c ∈ chart0 k ⊔ chart1 k d ↔ ∀ i : ℤ, d < i → i < 0 → c i = 0) ∧
      Module.finrank k (H0 k d) = (d + 1).toNat ∧
      Module.finrank k (H1 k d) = (-d - 1).toNat ∧
      (Module.finrank k (H0 k d) : ℤ) - (Module.finrank k (H1 k d) : ℤ) = d + 1 ∧
      Module.finrank k (H1 k d) = Module.finrank k (H0 k (-d - 2)) := by
  intro k _ d
  refine ⟨mem_sup_iff k d, finrank_H0 k d, finrank_H1 k d, ?_, ?_⟩
  · rw [finrank_H0, finrank_H1]; omega
  · rw [finrank_H0, finrank_H1]; congr 1; ring

end OMA.S_mo_221804_c2

theorem OMA.solution : type_of% @OMA.S_mo_221804_c2.main := OMA.S_mo_221804_c2.sol_aux
