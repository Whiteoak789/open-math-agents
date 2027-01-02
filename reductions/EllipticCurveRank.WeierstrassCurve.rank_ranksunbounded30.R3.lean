import FormalConjectures.Wikipedia.EllipticCurveRank
import Mathlib

-- Reduction EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30.R3 of EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30
-- Credit: @Zauberio

/-!
# Strict Two-Sided Rank Squeeze (`29 < r < 31`) for `ranksunbounded30`
-/

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R3

open Module (finrank)
open EllipticCurveRank.WeierstrassCurve

/-- The Mordell–Weil rank of `ranksunbounded30` lies strictly between `29` and `31`. -/
def H1 : Prop :=
  29 < finrank ℤ ranksunbounded30.Point ∧ finrank ℤ ranksunbounded30.Point < 31

/-- Natural-number strict squeeze `29 < n < 31 → n = 30`. -/
def H2 : Prop :=
  ∀ n : ℕ, 29 < n → n < 31 → n = 30

theorem main : H1 → H2 → type_of% @EllipticCurveRank.WeierstrassCurve.rank_ranksunbounded30 :=
  fun h1 h2 => h2 _ h1.1 h1.2

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_ranksunbounded30_R3
