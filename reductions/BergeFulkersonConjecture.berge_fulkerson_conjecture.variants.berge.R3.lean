import FormalConjectures.Wikipedia.BergeFulkersonConjecture
import Mathlib

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge.R3 of BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge
-- Credit: @Zauberio

/-!
# Even-Order Cubic Handshaking Reduction for Berge's 5-Matching Cover Conjecture
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R3

open SimpleGraph BergeFulkersonConjecture

/-- Berge's 5-matching cover conjecture restricted to even-order finite bridgeless cubic graphs. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless → Even (Fintype.card V) →
      ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet

/-- Handshaking lemma for cubic graphs: every finite 3-regular graph has an even number of vertices. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → Even (Fintype.card V)

theorem main : H1 → H2 → type_of% @BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.berge := by
  intro h1 h2 V _ _ G _ hcub hbr
  exact h1 G hcub hbr (h2 G hcub)

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_berge_R3
