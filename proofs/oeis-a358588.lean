import OMAStatements.S_oeis_a358588

/-!
# OEIS A358588: proof of Chai Wah Wu's recurrence and generating function

Proof: AI-generated with claude-code (model claude-fable-5-2), submitted by @VestigeClub.

Outline.
1. A forest is read off a binary tree (left subtree: the children of the first tree; right
   subtree: the rest of the forest). This is a bijection, so `a (n + 1)` is the number of binary
   trees with `n` nodes whose forest `f` satisfies `height (node f) = internal (node f)`.
2. A six-state automaton on binary trees tracks the height of the forest and the number of
   internal nodes. The states are: empty; only leaves; height 2 with the fewest internal nodes;
   height at least 3 with the fewest internal nodes; one more than the fewest (the trees
   counted); at least two more.
3. The transition table gives one equation between generating functions for each state. They
   determine the generating function of the counted state.
4. Taking coefficients of the generating function identity gives the recurrence.
-/

namespace OMA.P_oeis_a358588

open OMA.S_oeis_a358588 PowerSeries

/-- The forest of a binary tree. -/
def toF : BinaryTree Unit → OForest
  | .nil => .nil
  | .node _ l r => .cons (.node (toF l)) (toF r)

theorem toF_nodes (b : BinaryTree Unit) : (toF b).nodes = b.numNodes := by
  induction b <;> simp [toF, OForest.nodes, OTree.nodes, BinaryTree.numNodes, *] <;> omega

theorem toF_inj : Function.Injective toF := fun b => by
  induction b <;> intro c <;> cases c <;> grind [toF]

theorem surjF : ∀ f : OForest, ∃ b : BinaryTree Unit, toF b = f
  | .nil => ⟨.nil, rfl⟩
  | .cons (.node l) r => by
    obtain ⟨b, rfl⟩ := surjF l
    obtain ⟨c, rfl⟩ := surjF r
    exact ⟨.node () b c, rfl⟩

/-- The class of the forest `cons (node l) r` from the classes of `l` and `r`. -/
def δ : Fin 6 → Fin 6 → Fin 6 :=
  ![![1, 1, 2, 3, 4, 5], ![2, 2, 4, 4, 5, 5], ![3, 3, 4, 5, 5, 5], ![3, 3, 4, 5, 5, 5],
    ![4, 4, 5, 5, 5, 5], fun _ => 5]

/-- The class of the forest of a binary tree. -/
def st : BinaryTree Unit → Fin 6
  | .nil => 0
  | .node _ l r => δ (st l) (st r)

/-- What a class says about the height `h` of a forest `f` and the number `j` of internal nodes
of `node f`. -/
def inv (h j : ℕ) : Fin 6 → Prop :=
  ![h = 0 ∧ j = 0, h = 1 ∧ j = 1, h = 2 ∧ j = 2, 3 ≤ h ∧ j = h, 2 ≤ h ∧ j = h + 1,
    1 ≤ h ∧ h + 2 ≤ j]

theorem inv_st (b : BinaryTree Unit) :
    inv (toF b).height (OTree.node (toF b)).internal (st b) := by
  induction b with
  | nil => simp [inv, st, toF, OForest.height, OTree.internal]
  | node _ l r ihl ihr =>
    have e : (toF r).internal = (OTree.node (toF r)).internal - 1 := by
      cases r <;> simp [toF, OTree.internal, OForest.internal]
    simp only [toF, st, OForest.height, OTree.height, OTree.internal, e]
    revert ihl ihr
    generalize st l = s, st r = t
    fin_cases s <;> fin_cases t <;> simp [inv, δ] <;> omega

theorem good (b : BinaryTree Unit) :
    (OTree.node (toF b)).height = (OTree.node (toF b)).internal ↔ st b = 4 := by
  have H := inv_st b
  rw [OTree.height]
  generalize st b = s at H ⊢
  fin_cases s <;> simp [inv] at H ⊢ <;> omega

/-- The generating function of the binary trees in class `k`, by number of nodes. -/
noncomputable def g (k : Fin 6) : ℤ⟦X⟧ :=
  mk fun n => ∑ b ∈ BinaryTree.treesOfNumNodesEq n, if st b = k then 1 else 0

theorem fib (A C : Finset (BinaryTree Unit)) (D : Fin 6 → Fin 6 → ℤ) :
    ∑ l ∈ A, ∑ r ∈ C, D (st l) (st r) = ∑ i, ∑ j, (∑ l ∈ A, if st l = i then 1 else 0) *
      ((∑ r ∈ C, if st r = j then 1 else 0) * D i j) := by
  rw [← Finset.sum_fiberwise' A st fun i => ∑ r ∈ C, D i (st r)]
  simp_rw [← Finset.sum_fiberwise' C st (D _)]
  simp [Finset.mul_sum]

theorem g_rec (k : Fin 6) :
    g k = C (if 0 = k then 1 else 0) + X * ∑ i, ∑ j, if δ i j = k then g i * g j else 0 := by
  ext (_ | n)
  · simp [g, st, -Finset.sum_boole]
    congr
  · rw [map_add, coeff_succ_C, zero_add, coeff_succ_X_mul]
    simp only [g, coeff_mk, map_sum, apply_ite (coeff n), map_zero, coeff_mul,
      Finset.ite_sum_zero, BinaryTree.treesOfNumNodesEq_succ]
    rw [Finset.sum_comm_cycle, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_map, Finset.sum_product]
      exact (fib _ _ fun i j => if δ i j = k then 1 else 0).trans (by simp)
    · simp_rw [Set.PairwiseDisjoint, Set.Pairwise, Finset.disjoint_left]
      aesop

/-- The generating function identity, from the equations between the classes. -/
theorem gf : mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 - 3 * X + 1) ^ 2) =
    X ^ 5 * (-X ^ 2 + X - 1) := by
  have m : mk (fun n => (a n : ℤ)) = X * g 4 := by
    ext (_ | n)
    · have : ∀ t : OTree, t.nodes ≠ 0 := fun ⟨_⟩ => by simp [OTree.nodes]
      simp [a, this]
    · have : a (n + 1) = ((BinaryTree.treesOfNumNodesEq n).filter (st · = 4)).card := by
        rw [a, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
          (f := fun b => OTree.node (toF b)) fun _ _ h => toF_inj (OTree.node.inj h)]
        congr 1
        ext ⟨f⟩
        obtain ⟨b, rfl⟩ := surjF f
        simp [OTree.nodes, toF_nodes, good, toF_inj.eq_iff, add_comm 1]
      simp [g, this]
  have h0 : g 0 = 1 := by
    rw [g_rec]
    simp [show ∀ s t, δ s t ≠ 0 by decide]
  have h1 := g_rec 1
  have h2 := g_rec 2
  have h3 := g_rec 3
  have h4 := g_rec 4
  simp [Fin.sum_univ_six, δ, h0] at h1 h2 h3 h4
  have c : (X ^ 2 - 3 * X + 1) * (g 2 + g 3) = X * g 1 := by
    linear_combination (1 - X) * (h2 + h3) + X * (g 1 + g 2 + g 3) * h1
  have d : g 4 * (X ^ 2 - 3 * X + 1) ^ 2 = X ^ 3 * (g 1 + g 2) := by
    linear_combination (X ^ 2 - 3 * X + 1) * ((1 - X) * h4 + X * g 4 * h1) +
      X * (g 1 + g 2) * ((1 - X) * c + X * h1)
  rw [m]
  linear_combination -X * (1 - X) ^ 3 * d -
    X ^ 4 * ((1 - X) ^ 2 * h2 + ((1 - X) ^ 2 + X + X * (1 - X) * g 1) * h1)

end OMA.P_oeis_a358588

/-- A358588: Chai Wah Wu's recurrence and generating function. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a358588.main := by
  have h := OMA.P_oeis_a358588.gf
  refine ⟨fun n hn => ?_, h⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  ring_nf at h
  replace h := congrArg (PowerSeries.coeff (m + 8)) h
  simp [-eq_intCast, ← map_ofNat (PowerSeries.C (R := ℤ)), PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow] at h ⊢
  linarith
