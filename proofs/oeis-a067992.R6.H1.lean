import OMAReductions.R_oeis_a067992_R6
import Mathlib

/-!
Step H1 of `oeis-a067992.R6`.

Adapted from R. Gage, "Consecutive terms of OEIS A067992 are coprime", Zenodo record 25618117
(https://zenodo.org/records/25618117), licensed CC-BY-4.0. Changes: the declarations this hypothesis does not use
were removed, the inline copy of the statement and two global linter options were dropped, and a final bridge from the
reduction's hypothesis to the source's `Blocked` predicate was added.
-/
namespace RatioBridge
def Same (x y u v : ℕ) : Prop :=
  (x = u ∧ y = v) ∨ (x = v ∧ y = u)
def Spent (a : ℕ → ℕ) (n x y : ℕ) : Prop :=
  ∃ k < n, Same (a k) (a (k+1)) x y
structure Trail (a : ℕ → ℕ) (n : ℕ) : Prop where
  start : a 0 = 1
  pos : ∀ i, 0 < a i
  cop : ∀ i < n, (a i).Coprime (a (i+1))
  fresh : ∀ i < n, ¬ Spent a i (a i) (a (i+1))
  least : ∀ i < n, ∀ y, 0 < y → y < a (i+1) →
    (a i).Coprime y → Spent a i (a i) y
def Blocked (a : ℕ → ℕ) (n d x y : ℕ) : Prop :=
  Trail a n ∧ 1 < d ∧ 0 < x ∧ 0 < y ∧ x ≠ y ∧ x.Coprime y ∧
  a n = d*x ∧ ¬ Spent a n x y ∧
  ∀ w, 0 < w → w < d*y → (a n).Coprime w → Spent a n (a n) w
end RatioBridge
namespace UTopNine
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
theorem swap (x y : ℕ) : ratio x y = ratio y x := min_comm _ _
theorem ordered {x y : ℕ} (hx : 0 < x) (h : x ≤ y) :
    ratio x y = (x : ℚ) / y := by
  have hy : 0 < y := hx.trans_le h
  apply min_eq_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Nat.mul_le_mul h h
theorem one_order {x y u v : ℕ}
    (hx : 0 < x) (hu : 0 < u) (h : x ≤ y) (g : u ≤ v)
    (hxy : x.Coprime y) (huv : u.Coprime v)
    (he : ratio x y = ratio u v) : x = u ∧ y = v := by
  have hy := hx.trans_le h
  have hv := hu.trans_le g
  rw [ordered hx h, ordered hu g,
    div_eq_div_iff (by positivity) (by positivity)] at he
  have e : x*v = u*y := by exact_mod_cast he
  have a := hxy.dvd_of_dvd_mul_right (m := u) (by rw [← e]; simp)
  have b := huv.dvd_of_dvd_mul_right (m := x) (by rw [e]; simp)
  have ex := Nat.dvd_antisymm a b
  subst u
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hx e.symm⟩
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
namespace Top64
namespace RatioBridge
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end Top64
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top49
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top49
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top43
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top43
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top40
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top40
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top36
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top36
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top35
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top35
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top34
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top34
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top33
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top33
namespace RatioDyadic
end RatioDyadic
namespace RatioBridge.Top32
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L u v : ℕ} {s : Finset ℕ}
open RatioDyadic
end RatioBridge.Top32
namespace RatioBridge
open Finset OMA.S_oeis_a067992
end RatioBridge
end UTopNine
namespace UNextThirteen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
namespace Step30
end Step30
namespace Step29
end Step29
namespace Strong
namespace Step28
end Step28
namespace Step27
end Step27
namespace Step26
end Step26
namespace Step25
end Step25
namespace Step24
end Step24
namespace Step23
end Step23
namespace Step22
end Step22
namespace Step21
end Step21
namespace Step20
end Step20
namespace Step19
end Step19
end Strong
open Strong
end RatioBridge
end UNextThirteen
namespace UArriveSix
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (swap)
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
namespace Original
open RatioDyadic
open RatioDyadic
end Original
namespace Split
open RatioDyadic
end Split
namespace Fast
open RatioDyadic
end Fast
end RatioBridge
end UArriveSix
namespace UArriveThirteen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
namespace Sieve19
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve19
namespace Sieve19
open Finset
end Sieve19
namespace Sieve19
open Finset
end Sieve19
namespace Sieve20
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve20
namespace Sieve20
open Finset
end Sieve20
namespace Sieve20
open Finset
end Sieve20
namespace Sieve23
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve23
namespace Sieve23
open Finset
end Sieve23
namespace Sieve23
open Finset
end Sieve23
namespace Sieve25
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve25
namespace Sieve25
open Finset
end Sieve25
namespace Sieve25
open Finset
end Sieve25
namespace Sieve26
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve26
namespace Sieve26
open Finset
end Sieve26
namespace Sieve26
open Finset
end Sieve26
namespace Sieve27
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve27
namespace Sieve27
open Finset
end Sieve27
namespace Sieve27
open Finset
end Sieve27
namespace Sieve28
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end Sieve28
namespace Sieve28
open Finset
end Sieve28
namespace Sieve28
open Finset
end Sieve28
namespace Sieve19
open Finset
end Sieve19
namespace Sieve20
open Finset
end Sieve20
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n u v k m t L : ℕ} {s : Finset ℕ}
namespace Cost19
end Cost19
namespace Cost20
end Cost20
namespace Cost21
end Cost21
namespace Cost22
end Cost22
namespace Cost23
end Cost23
namespace Cost24
end Cost24
namespace Cost25
end Cost25
namespace Cost26
end Cost26
namespace Cost27
end Cost27
namespace Cost28
end Cost28
namespace CostSmall19
end CostSmall19
namespace CostSmall20
end CostSmall20
namespace CostLittle19
end CostLittle19
end RatioBridge
end UArriveThirteen
namespace UFinishFour
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
open Finset
namespace RatioBatch
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
namespace Falling
end Falling
namespace Mass27
end Mass27
namespace Missing
end Missing
namespace Mass32
end Mass32
namespace Mass34
end Mass34
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
variable {b z : ℕ}
variable {u v f : ℕ}
namespace Early
namespace E32
end E32
namespace E34
end E34
namespace Boost
end Boost
end Early
namespace E27
end E27
end RatioBridge
end UFinishFour
namespace UCropTen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace ShortSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end ShortSieve
namespace ShortSieve
open Finset
end ShortSieve
namespace ShortSieve
open Finset
end ShortSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
namespace Cut30
open RatioDyadic
end Cut30
namespace Cut29
open RatioDyadic
end Cut29
namespace Cut28
open RatioDyadic
end Cut28
namespace Cut27
open RatioDyadic
end Cut27
namespace Cut26
open RatioDyadic
end Cut26
namespace Cut25
open RatioDyadic
end Cut25
namespace Cut24
open RatioDyadic
end Cut24
namespace Cut23
open RatioDyadic
end Cut23
namespace Cut22
open RatioDyadic
end Cut22
namespace Cut21
open RatioDyadic
end Cut21
end RatioBridge
end UCropTen
namespace UEndFive
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open Finset
end RatioBridge
namespace EndHigh
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace E23
open RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E23
namespace E22
open RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E22
namespace E21
open RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E21
end EndHigh
namespace EndLow
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace E20
open RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E20
namespace E19
open RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end E19
end EndLow
namespace Drop
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace D22
open RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end D22
namespace D21
open RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end D21
namespace D20
open RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end D20
end Drop
namespace Gap23
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end Gap23
namespace RatioBridge
end RatioBridge
end UEndFive
namespace UPrimeFive
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
namespace Narrow
end Narrow
namespace Wide
end Wide
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
namespace PRows
end PRows
namespace P257
end P257
namespace P258
end P258
namespace P247
end P247
namespace P248
end P248
end RatioBridge
end UPrimeFive
namespace ULowSeven
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open Finset
end RatioBridge
namespace Bills20
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end Bills20
namespace Bills19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end Bills19
namespace First19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end First19
namespace Second19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end Second19
namespace Crop20
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end Crop20
namespace Crop19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end Crop19
namespace Low19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end Low19
namespace Strip19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end Strip19
namespace Fall19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end Fall19
namespace RatioBridge
end RatioBridge
end ULowSeven
namespace UFarFive
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open Finset
end RatioBridge
namespace FarJoin
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end FarJoin
namespace FarHeightPart
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
end FarHeightPart
namespace FarSquarePart
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
end FarSquarePart
namespace FarComparable
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
end FarComparable
namespace FarMid
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
end FarMid
namespace RatioBridge
end RatioBridge
end UFarFive
namespace UBoostThree
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic
end RatioBatch
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
open Finset
namespace RatioBatch
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
namespace Falling
end Falling
namespace Mass27
end Mass27
namespace Missing
end Missing
namespace Mass25
end Mass25
namespace Mass26
end Mass26
end RatioBridge
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace Gap50
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
variable {s e : Finset ℕ} {m : ℕ}
end Rough
namespace Rough
open Finset
variable {s e : Finset ℕ} {m : ℕ}
end Rough
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
variable {b z : ℕ}
end RatioBridge
end Gap50
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
variable {b z : ℕ}
variable {u v f : ℕ}
namespace NEnd26
variable {u v f : ℕ}
end NEnd26
namespace NTransit26
variable {u v f : ℕ}
end NTransit26
namespace NBoost26
variable {u v f : ℕ}
end NBoost26
namespace NEnd25
variable {u v f : ℕ}
end NEnd25
namespace NBase25
variable {u v f : ℕ}
end NBase25
namespace NTransit25
variable {u v f : ℕ}
end NTransit25
namespace NBoost25
variable {u v f : ℕ}
end NBoost25
namespace NEnd24
variable {u v f : ℕ}
end NEnd24
namespace NBase24
variable {u v f : ℕ}
end NBase24
namespace NTransit24
variable {u v f : ℕ}
end NTransit24
namespace NBoost24
variable {u v f : ℕ}
end NBoost24
end RatioBridge
end UBoostThree
namespace UThinGrid
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
end RatioBatch
open Finset
namespace RatioBatch
end RatioBatch
namespace RatioBatch
end RatioBatch
namespace RatioBatch
end RatioBatch
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
namespace RatioBatch
end RatioBatch
namespace RatioBridge
end RatioBridge
end UThinGrid
namespace ULastSevenFields
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (swap)
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
section
open RatioBridge RatioSieve
namespace Rpivot
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n u v t d p : ℕ}
open RatioBatch
end RatioBridge
end Rpivot
namespace Rnarrow
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n u v t d p : ℕ}
open RatioBatch
end RatioBridge
end Rnarrow
namespace Rcost
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m x p : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b p y t d : ℕ}
open RatioBatch
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t y d : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBatch
variable {a : ℕ → ℕ} {n u v p d : ℕ}
end RatioBridge
end Rcost
namespace Rstrip
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b p y t d : ℕ}
open RatioBatch
end RatioBridge
end Rstrip
namespace Rready
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m : ℕ}
variable {x p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m p x : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w k t L : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b p y t d : ℕ}
open RatioBatch
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
end Rready
end
namespace Forward
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n : ℕ}
open RatioPeriod
variable {d x y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n d x y : ℕ}
open RatioSieve
end RatioBridge
end Forward
namespace FinalDrop
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {x : ℕ}
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Rough Finset
variable {a : ℕ → ℕ} {n b c : ℕ}
end RatioBridge
namespace PairWheel
open Finset
end PairWheel
namespace RatioBridge
open Finset Rough RatioSieve
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end FinalDrop
namespace RatioBridge
end RatioBridge
end ULastSevenFields
namespace USmallEighteen
open _root_.RatioBridge (Same Spent Trail Blocked)
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
namespace NReserve18
namespace RatioBatch
open Finset
end RatioBatch
end NReserve18
namespace NSmallStock18
open Finset
end NSmallStock18
namespace NBudget18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
end RatioBridge
end NBudget18
namespace NFixedEarly18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NFixedEarly18
namespace NFixedLater18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NFixedLater18
namespace NFixedLast18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NFixedLast18
namespace NPivot18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
open RatioSieve
end RatioBridge
end NPivot18
namespace NLowCrop18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end NLowCrop18
namespace NLowStrip18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end NLowStrip18
namespace NFall18New
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end NFall18New
namespace NFall19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace Rough
open Finset
end Rough
namespace Rough
open Finset
end Rough
namespace RatioBridge
open Finset Rough
variable {a : ℕ → ℕ} {n b : ℕ}
end RatioBridge
end NFall19
namespace NStrip19
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end NStrip19
namespace NNine18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
end NNine18
namespace NEnd18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {k t L : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b u v f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end NEnd18
namespace NBills18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {x p : ℕ}
variable {u v : ℕ}
end RatioBridge
end NBills18
namespace NCrop18
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
end RatioDyadic
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
variable {u v : ℕ}
open RatioDyadic
end RatioBridge
end NCrop18
namespace RatioBridge
end RatioBridge
end USmallEighteen
namespace RatioBridge
end RatioBridge
open RatioBridge (Same Spent Trail Blocked)
namespace BandsTen
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
variable {b c U V H e f : ℕ} {q : Finset ℕ}
end RatioBridge
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {n v u t p d : ℕ} {a : ℕ → ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
variable {q p r : Finset ℕ} {b c e f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
end BandsTen
namespace BandsSix
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge.High
open Finset RatioBatch
end RatioBridge.High
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge.High
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.High
namespace RatioBridge.High
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.High
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge.Plain
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.Plain
namespace RatioBridge.Plain
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.Plain
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge.Broad
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.Broad
namespace RatioBridge.Broad
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.Broad
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
open Finset RatioBatch
variable {k : ℕ}
end RatioBridge.Rise
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge.Rise
namespace RatioBridge.Rise
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
variable {k : ℕ}
variable {u v d : ℕ}
end RatioBridge.Rise
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
open RatioSieve
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {n v u t p d : ℕ} {a : ℕ → ℕ}
end RatioBridge.Spread
namespace RatioBridge.Spread
open Finset
variable {n v u d : ℕ} {a : ℕ → ℕ}
end RatioBridge.Spread
namespace RatioBridge
end RatioBridge
end BandsSix
namespace NearUnified
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
variable {b c U V H e f : ℕ} {q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
open RatioBalance
variable {q p r : Finset ℕ} {b c e f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
variable {q p r : Finset ℕ} {b c e f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
end NearUnified
namespace FlipUnited
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u p B G : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioPeriod
variable {d x y : ℕ}
end RatioBridge
namespace RoofPart
namespace InnerBatch
open Finset
end InnerBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace InnerBatch
open Finset
end InnerBatch
namespace InnerSieve
open Finset InnerBatch
variable {v y : ℕ}
end InnerSieve
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
end RoofPart
namespace BackPart
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace RatioBridge
open Finset InnerSieve
end RatioBridge
namespace InnerBatch
open Finset
end InnerBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
end RatioBridge
namespace RatioBridge
open Finset InnerBatch
variable {s : Finset ℕ} {t : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
end RatioBridge
end BackPart
namespace RatioBridge
end RatioBridge
end FlipUnited
namespace CompositeUnited
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioParity
open Finset
end RatioParity
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioDyadic
open Nat Finset
end RatioDyadic
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBatch
open RatioDyadic Finset
end RatioBatch
namespace RatioBridge
open Finset RatioDyadic
variable {a : ℕ → ℕ} {n u v t d : ℕ}
end RatioBridge
namespace Forward
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace InnerSieve
open Finset
end InnerSieve
namespace InnerSieve
open Finset
end InnerSieve
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open InnerBalance
end RatioBridge
namespace InnerBatch
open Finset
end InnerBatch
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n : ℕ}
open RatioPeriod
variable {d x y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n d x y : ℕ}
open InnerSieve
end RatioBridge
end Forward
namespace RatioBridge
end RatioBridge
end CompositeUnited
namespace TinyComplete
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m k b u v t w x g L : ℕ}
variable {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n k u v : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v u d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace Tri
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
variable {u v p r : ℕ}
open InnerBalance
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
open InnerBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace RatioBridge
open InnerSieve Finset
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d b : ℕ} {s : Finset ℕ}
end RatioBridge
end Tri
namespace Ten
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
variable {u v p r : ℕ}
open InnerBalance
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
open InnerBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace RatioBridge
open InnerSieve Finset
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v : ℕ}
end RatioBridge
end Ten
namespace MiniPart
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
variable {u v p r : ℕ}
open InnerBalance
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
open InnerBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace RatioBridge
open InnerSieve Finset
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerSieve
variable {a : ℕ → ℕ} {n v u b t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u d : ℕ}
end RatioBridge
end MiniPart
namespace EndPart
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
variable {u v p r : ℕ}
open InnerBalance
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
open InnerBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v u L : ℕ} {s : Finset ℕ}
end RatioBridge
end EndPart
namespace RowPart
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace InnerSieve
open Finset
end InnerSieve
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset InnerBalance InnerSieve
variable {a : ℕ → ℕ} {n v t k m b u : ℕ}
end RatioBridge
end RowPart
namespace RatioBridge
open Finset
end RatioBridge
namespace TwoPart
namespace RatioBridge
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
end RatioBridge
namespace InnerBatch
open Finset
end InnerBatch
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace InnerSieve
open Finset
end InnerSieve
namespace InnerParity
open Finset
end InnerParity
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
variable {b u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
variable {k : ℕ}
variable {d : ℕ}
end RatioBridge
end TwoPart
namespace ThreePart
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace InnerBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end InnerBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
open InnerBalance
variable {u v p r : ℕ}
open InnerBalance
variable {u v : ℕ}
variable {t L k : ℕ}
end RatioBridge
namespace InnerParity
open Finset
end InnerParity
namespace InnerParity
open Finset
end InnerParity
namespace RatioBridge
open Finset InnerBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
open InnerBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace InnerSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end InnerSieve
namespace RatioBridge
open Finset RatioPeriod InnerSieve
variable {a : ℕ → ℕ} {n b c t y q v d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v d : ℕ}
end RatioBridge
end ThreePart
namespace RatioBridge
variable {a : ℕ → ℕ} {n v d : ℕ}
end RatioBridge
end TinyComplete
namespace RatioBridge
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
namespace Early
end Early
namespace Image
end Image
namespace Composite
end Composite
namespace Upper
end Upper
end RatioBridge
namespace RatioBridge
theorem reversed {x y u v : ℕ} (h : Same x y u v) : Same x y v u :=
  h.symm
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n v m k u t L : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v m d : ℕ}
end RatioBridge
namespace RatioParity
open Finset
end RatioParity
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k d : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
variable {b c U V H e f : ℕ} {q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge.Image
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge.Image
namespace RatioBridge.Composite
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge.Composite
namespace RatioBridge.Upper
open Finset
variable {a : ℕ → ℕ} {n u v b : ℕ}
end RatioBridge.Upper
namespace RatioBridge
namespace Image
open Finset
end Image
namespace Composite
open Finset
end Composite
namespace Upper
open Finset
end Upper
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
variable {s : Finset ℕ} {t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
variable {s : Finset ℕ} {t : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v b c H e f : ℕ} {s q : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v t k d : ℕ} {s : Finset ℕ}
variable {q p r : Finset ℕ} {b c e f : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v d V W H e f g : ℕ}
end RatioBridge
namespace RatioBridge
variable {a : ℕ → ℕ} {n u v d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
variable {p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v d : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
variable {a : ℕ → ℕ} {n b t y L E : ℕ}
variable {u v k d : ℕ}
variable {m p : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b t y L E u v k d : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioParity
open Finset
end RatioParity
namespace RatioBatch
open Finset
variable {k v : ℕ}
end RatioBatch
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m g w u v p t : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n b c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u p v k d : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
end RatioBridge
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset RatioPeriod
variable {a : ℕ → ℕ} {n b c t y q : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v u b t : ℕ}
end RatioBridge
namespace RatioBridge
open RatioSieve Finset
variable {a : ℕ → ℕ} {n u v k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u p v k d : ℕ}
end RatioBridge
namespace RatioBridge
open OMA.S_oeis_a067992
export _root_.UTopNine.RatioBridge (swap one_order)
theorem unique {x y u v : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hxy : x.Coprime y) (huv : u.Coprime v)
    (he : ratio x y = ratio u v) : Same x y u v := by
  rcases le_total x y with a | a <;> rcases le_total u v with b | b
  · exact .inl (one_order hx hu a b hxy huv he)
  · rw [swap u v] at he
    exact .inr (one_order hx hv a b hxy huv.symm he)
  · rw [swap x y] at he
    exact .inr (one_order hy hu a b hxy.symm huv he).symm
  · rw [swap x y, swap u v] at he
    exact .inl (one_order hy hv a b hxy.symm huv.symm he).symm
theorem used {a : ℕ → ℕ} {i y : ℕ} (hp : ∀ j, 0 < a j)
    (hc : ∀ j < i, (a j).Coprime (a (j+1)))
    (hy : 0 < y) (hcy : (a i).Coprime y)
    (h : ¬ Admissible a (i+1) y) : Spent a i (a i) y := by
  unfold Admissible at h
  push Not at h
  obtain ⟨k,hk,hi,e⟩ := h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [Nat.add_sub_cancel, Nat.succ_eq_add_one] at e
  rw [swap (a (j+1)), swap y] at e
  exact ⟨j, by omega, unique (hp j) (hp _) (hp _) hy
    (hc j (by omega)) hcy e⟩
end RatioBridge
namespace RatioBridge
variable {a b : ℕ → ℕ} {n m : ℕ}
theorem prefix_spent {k x y : ℕ} (eq : ∀ i ≤ k, a i = b i)
    (h : Spent a k x y) : Spent b k x y := by
  obtain ⟨j,hj,e⟩ := h
  refine ⟨j,hj,?_⟩
  rwa [← eq j hj.le,← eq (j+1) hj]
theorem prefix_le (ha : Trail a n) (hb : Trail b m)
    {k : ℕ} (ka : k < n) (kb : k < m)
    (eq : ∀ i ≤ k, a i = b i) : a (k+1) ≤ b (k+1) := by
  by_contra! lt
  have cop := hb.cop k kb
  rw [← eq k le_rfl] at cop
  have used := ha.least k ka _ (hb.pos _) lt cop
  rw [eq k le_rfl] at used
  exact hb.fresh k kb (prefix_spent eq used)
theorem prefix_agree (ha : Trail a n) (hb : Trail b m) :
    ∀ k ≤ n, k ≤ m → a k = b k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro kn km
    cases k with
    | zero => exact ha.start.trans hb.start.symm
    | succ i =>
      have eq : ∀ j ≤ i, a j = b j :=
        fun j hj => ih j (by omega) (by omega) (by omega)
      exact le_antisymm (prefix_le ha hb kn km eq)
        (prefix_le hb ha km kn (fun j hj => (eq j hj).symm))
def SafePrefix (b : ℕ → ℕ) (m : ℕ) : Prop :=
  Trail b m ∧ ∀ k < m, ∀ d x y : ℕ, 1 < d → 0 < x → 0 < y →
    b k = d*x → x.Coprime y → ¬ Spent b k x y → b (k+1) < d*y
theorem prefix_excludes (safe : SafePrefix b m) {d x y : ℕ}
    (used : Spent b m x y) : ¬ Blocked a n d x y := by
  rintro ⟨ha,hd,hx,hy,_,cop,eq,free,least⟩
  have agree := prefix_agree ha safe.1
  rcases le_or_gt m n with done | early
  · obtain ⟨j,hj,e⟩ := used
    apply free
    refine ⟨j,hj.trans_le done,?_⟩
    rwa [agree j (by omega) hj.le,agree (j+1) (by omega) hj]
  have same : ∀ i ≤ n, b i = a i :=
    fun i hi => (agree i hi (hi.trans early.le)).symm
  have cur := same n le_rfl
  have lt := safe.2 n early d x y hd hx hy (cur.trans eq) cop
    (fun spent => free (prefix_spent same spent))
  have step := safe.1.cop n early
  rw [cur] at step
  have old := least _ (safe.1.pos _) lt step
  rw [← cur] at old
  exact safe.1.fresh n early (prefix_spent (fun i hi => (same i hi).symm) old)
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
variable {b : ℕ → ℕ} {m r k : ℕ}
def Reached (b : ℕ → ℕ) (k r : ℕ) : Prop :=
  ∀ x, 0 < x → x < r → ∃ j < k, b j = x ∧ r ≤ x+b (j+1)
def Checkpoints (b : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ i < m, ∃ k ≤ i, ∃ r, Reached b k r ∧ b i+b (i+1) < 2*(r+1)
theorem triangle_spent (h : Trail b m) (cut : Reached b k r)
    (km : k ≤ m) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (cop : x.Coprime y) (small : x+y ≤ r) : Spent b k x y := by
  obtain ⟨j,hj,e,hi⟩ := cut x hx (by omega)
  rcases lt_or_eq_of_le (show y ≤ b (j+1) by omega) with lt | eq
  · have old := h.least j (hj.trans_le km) y hy lt (e.symm ▸ cop)
    rw [e] at old
    obtain ⟨l,hl,edge⟩ := old
    exact ⟨l,hl.trans hj,edge⟩
  exact ⟨j,hj,Or.inl ⟨e,eq.symm⟩⟩
theorem safe_of_checkpoints (h : Trail b m) (cuts : Checkpoints b m) :
    SafePrefix b m := by
  refine ⟨h,?_⟩
  intro i hi d x y hd hx hy eq cop fresh
  obtain ⟨k,hk,r,cut,small⟩ := cuts i hi
  have big : r < x+y := by
    by_contra! low
    obtain ⟨j,hj,e⟩ := triangle_spent h cut (hk.trans hi.le) hx hy cop low
    exact fresh ⟨j,hj.trans_le hk,e⟩
  rw [eq] at small
  have le := Nat.mul_le_mul (show 2 ≤ d from hd) big
  rw [mul_add d] at le
  omega
def TriangleWitness (r : ℕ) : Prop :=
  ∃ b m, Trail b m ∧ Checkpoints b m ∧ Reached b m r
theorem triangle_excludes (cert : TriangleWitness r)
    {a : ℕ → ℕ} {n d x y : ℕ} (small : x+y ≤ r) :
    ¬ Blocked a n d x y := by
  obtain ⟨b,m,h,cuts,cut⟩ := cert
  intro block
  have obstruct := block
  obtain ⟨_,_,hx,hy,_,cop,_⟩ := block
  have used := triangle_spent h cut le_rfl hx hy cop small
  exact prefix_excludes (safe_of_checkpoints h cuts) used obstruct
end RatioBridge
namespace RatioBridge
open OMA.S_oeis_a067992
end RatioBridge
namespace RatioBridge
open Finset OMA.S_oeis_a067992
open Finset
def edge (v : ℕ) := (109*v+99)/100
end RatioBridge
namespace PoolProof
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end PoolProof
namespace DoubleFee
open RatioBridge (Same Spent Trail Blocked)
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v t : ℕ} {s : Finset ℕ}
end RatioBridge
end DoubleFee
namespace RatioBridge
open Finset
namespace Small
variable {a : ℕ → ℕ} {n u v b : ℕ}
end Small
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
open RatioBridge (Same Spent Trail Blocked)
namespace ResetLate
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
end ResetLate
namespace ResetPool
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end ResetPool
namespace ResetFront
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
end ResetFront
namespace ShortPool
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
end ShortPool
namespace ReserveBound
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset
end RatioBridge
end ReserveBound
namespace ReserveMiss
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
end ReserveMiss
namespace FourLink
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
variable {a : ℕ → ℕ} {n v b : ℕ}
end RatioBridge
end FourLink
namespace ShortCut
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v : ℕ}
end RatioBridge
end ShortCut
namespace ForwardBand
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioSieve
open Finset
end RatioSieve
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
variable {k t L : ℕ}
open RatioBalance
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioPeriod
open Finset
variable {x a b d y : ℕ}
end RatioPeriod
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n : ℕ}
open RatioPeriod
variable {d x y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n d x y : ℕ}
open RatioSieve
end RatioBridge
end ForwardBand
namespace RatioBridge
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
open RatioBridge (Same Spent Trail Blocked)
namespace OddBack
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
end RatioBridge
end OddBack
namespace OddIncome
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
end OddIncome
namespace TinyDeep
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
end RatioBridge
end TinyDeep
namespace DeepBack
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b : ℕ}
end RatioBridge
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v k t : ℕ} {s : Finset ℕ}
end RatioBridge
end DeepBack
namespace Plus
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
end Plus
namespace PlusCut
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n u v p b k T : ℕ}
variable {a : ℕ → ℕ} {n m g w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v p x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n v b t u T k : ℕ}
end RatioBridge
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
end PlusCut
namespace PlusRates
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
end PlusRates
namespace PlusEnd
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
variable {s : Finset ℕ} {t : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end PlusEnd
namespace TinyRates
namespace RatioSieve
open Finset
variable {s : Finset ℕ} {a b p : ℕ}
end RatioSieve
namespace RatioBridge
open Finset RatioSieve
end RatioBridge
end TinyRates
namespace TinySlots
namespace RatioBatch
open Finset
end RatioBatch
namespace RatioBridge
open Finset
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
end RatioBridge
namespace RatioBridge
open Finset RatioBatch
variable {s : Finset ℕ} {t : ℕ}
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBalance
open Finset
variable {a : ℕ → ℕ} {l : ℕ → Bool} {x n k : ℕ}
end RatioBalance
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b w : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
variable {a : ℕ → ℕ} {n m u v t L k : ℕ} {s : Finset ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m v b c t : ℕ}
variable {u k : ℕ}
end RatioBridge
namespace RatioBridge
open Finset RatioBalance
variable {a : ℕ → ℕ} {n m u k x : ℕ}
variable {v b p : ℕ}
variable {c t y : ℕ}
end RatioBridge
namespace RatioBridge
open Finset
end RatioBridge
end TinySlots
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioBridge
end RatioBridge
namespace RatioState
def get (s x : ℕ) := Nat.land (Nat.shiftRight s (Nat.mul 13 x)) 8191
def put (s x y : ℕ) :=
  Nat.add s (Nat.shiftLeft (Nat.sub y (get s x)) (Nat.mul 13 x))
def seek (s x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, y =>
    bif Nat.beq (Nat.gcd x y) 1 then
      bif Nat.ble x (get s y) then seek s x k (Nat.add y 1) else y
    else seek s x k (Nat.add y 1)
inductive State
  | bad
  | good (s x bound : ℕ)
def step : State → State
  | .bad => .bad
  | .good s x r =>
    let y := seek s x 32 (Nat.add (get s x) 1)
    bif Nat.beq y 0 then .bad
    else bif Nat.ble 8192 y then .bad
    else bif Nat.ble (Nat.mul 2 (Nat.add r 1)) (Nat.add x y) then .bad
    else .good (put s x y) y r
def fill (s : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | r, k+1 => Nat.ble r (Nat.add (k+1) (get s (k+1))) && fill s r k
def renew (r : ℕ) : State → State
  | .bad => .bad
  | .good s x _ => bif fill s r (r-1) then .good s x r else .bad
def moves : ℕ → State → State
  | 0, z => z
  | k+1, z => step (moves k z)
def chunks : ℕ → State → State
  | 0, z => z
  | k+1, z => moves 64 (chunks k z)
def run (z : State) (r n : ℕ) :=
  moves (n%64) (chunks (n/64) (renew r z))
def plan : List (ℕ × ℕ) → State → State
  | [], z => z
  | (r,n)::ps, z => plan ps (run z r n)
def early : List (ℕ × ℕ) :=
  [(1,2),(2,3),(4,4),(5,9),(7,2),(9,22),(13,42),(19,116),(31,330)]
def accept : State → Bool
  | .bad => false
  | .good _ _ _ => true
end RatioState
namespace RatioState
variable {s x y z : ℕ}
theorem digit (s x : ℕ) : get s x = s / 2^(13*x) % 8192 := by
  change (s >>> (13*x)) &&& (2^13-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
theorem put_eq (s x y : ℕ) : put s x y = s + ((y-get s x) <<< (13*x)) := rfl
theorem write_div (s x y : ℕ) :
    put s x y / 2^(13*x) = s / 2^(13*x) + (y-get s x) := by
  rw [put_eq,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _ (by positivity)]
theorem write_same (lo : get s x < y) (hi : y < 8192) :
    get (put s x y) x = y := by
  rw [digit,write_div,Nat.add_mod,← digit,
    Nat.mod_eq_of_lt (by omega : y-get s x < 8192),
    Nat.add_sub_of_le lo.le,Nat.mod_eq_of_lt hi]
theorem write_other (lo : get s x < y) (hi : y < 8192) (ne : z ≠ x) :
    get (put s x y) z = get s z := by
  rw [digit,digit]
  rcases lt_or_gt_of_ne ne with lt | gt
  · have dv : 2^(13*z)*8192 ∣ 2^(13*x) := by
      rw [show 8192 = 2^13 by decide,← pow_add]
      exact Nat.pow_dvd_pow _ (by omega)
    obtain ⟨t,et⟩ := dv
    rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,
      put_eq,Nat.shiftLeft_eq,et,mul_left_comm (y-get s x),
      Nat.add_mul_mod_self_left]
  have up : put s x y / 2^(13*x) / 8192 =
      s / 2^(13*x) / 8192 := by
    rw [write_div]
    have rem := Nat.div_add_mod (s / 2^(13*x)) 8192
    rw [← digit] at rem
    apply Nat.div_eq_of_lt_le <;> omega
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at up
  have eq : 2^(13*z) = 2^(13*x)*8192*2^(13*z-(13*x+13)) := by
    rw [show 8192 = 2^13 by decide,← pow_add,← pow_add,
      Nat.add_sub_of_le (by omega)]
  rw [eq,← Nat.div_div_eq_div_mul,up,Nat.div_div_eq_div_mul]
end RatioState
namespace RatioState
theorem seek_spec {s x k a y : ℕ} (eq : seek s x k a = y) (pos : 0 < y) :
    a ≤ y ∧ x.Coprime y ∧ get s y < x ∧
    ∀ z, a ≤ z → z < y → x.Coprime z → x ≤ get s z := by
  induction k generalizing a with
  | zero => simp [seek] at eq; omega
  | succ k ih =>
    rw [seek] at eq
    simp only [Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq] at eq
    have more (e : seek s x k (a+1) = y)
        (bad : x.Coprime a → x ≤ get s a) :
        a ≤ y ∧ x.Coprime y ∧ get s y < x ∧
        ∀ z, a ≤ z → z < y → x.Coprime z → x ≤ get s z := by
      obtain ⟨le,cp,lt,skip⟩ := ih e
      refine ⟨by omega,cp,lt,?_⟩
      intro z lo hi cop
      rcases eq_or_lt_of_le lo with rfl | gt
      · exact bad cop
      exact skip z gt hi cop
    split_ifs at eq with c l
    · exact more eq (fun _ => l)
    · subst y; exact ⟨le_rfl,c,by omega,by intros; omega⟩
    exact more eq (fun cop => (c cop.gcd_eq_one).elim)
end RatioState
namespace RatioState
open RatioBridge
variable {a b : ℕ → ℕ} {m s x y r : ℕ}
def History (a : ℕ → ℕ) (m s : ℕ) : Prop :=
  ∀ t z, 0 < z → (z ≤ get s t ↔
    ∃ i < m, a i = t ∧ z ≤ a (i+1))
theorem used_iff (h : Trail a m) (hist : History a m s)
    (hx : 0 < x) (hy : 0 < y) (cop : x.Coprime y) :
    Spent a m x y ↔ y ≤ get s x ∨ x ≤ get s y := by
  rw [hist x y hy,hist y x hx]
  constructor
  · rintro ⟨i,hi,⟨e,f⟩ | ⟨e,f⟩⟩
    · exact Or.inl ⟨i,hi,e,f.ge⟩
    exact Or.inr ⟨i,hi,e,f.ge⟩
  have one {u v : ℕ} (hv : 0 < v) (c : u.Coprime v)
      (hit : ∃ i < m, a i = u ∧ v ≤ a (i+1)) : Spent a m u v := by
    obtain ⟨i,hi,e,le⟩ := hit
    rcases lt_or_eq_of_le le with lt | eq
    · have old := h.least i hi v hv lt (e.symm ▸ c)
      rw [e] at old
      obtain ⟨j,hj,z⟩ := old
      exact ⟨j,hj.trans hi,z⟩
    exact ⟨i,hi,Or.inl ⟨e,eq.symm⟩⟩
  rintro (l | r)
  · exact one hy cop l
  obtain ⟨i,hi,e⟩ := one hx cop.symm r
  exact ⟨i,hi,reversed e⟩
theorem next_history (hist : History a m s) (same : ∀ i ≤ m, a i = b i)
    (cur : a m = x) (dest : b (m+1) = y)
    (lo : get s x < y) (hi : y < 8192) :
    History b (m+1) (put s x y) := by
  intro t z hz
  have eq : (∃ i < m+1, b i = t ∧ z ≤ b (i+1)) ↔
      (z ≤ get s t ∨ x = t ∧ z ≤ y) := by
    rw [hist t z hz]
    constructor
    · rintro ⟨i,le,e,f⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ le) with lt | rfl
      · exact Or.inl ⟨i,lt,(same i lt.le).trans e,by rwa [same _ lt]⟩
      exact Or.inr ⟨cur.symm.trans ((same _ le_rfl).trans e),f.trans dest.le⟩
    rintro (⟨i,lt,e,f⟩ | ⟨e,f⟩)
    · exact ⟨i,by omega,(same i lt.le).symm.trans e,by rwa [← same _ lt]⟩
    exact ⟨m,by omega,(same m le_rfl).symm.trans (cur.trans e),f.trans dest.ge⟩
  rw [eq]
  by_cases ht : t = x
  · subst t
    rw [write_same lo hi]
    omega
  rw [write_other lo hi ht]
  omega
theorem next_trail (h : Trail a m) (same : ∀ i ≤ m, a i = b i)
    (pos : ∀ i, 0 < b i) (dest : b (m+1) = y)
    (cp : (a m).Coprime y) (free : ¬ Spent a m (a m) y)
    (least : ∀ z, 0 < z → z < y → (a m).Coprime z → Spent a m (a m) z) :
    Trail b (m+1) := by
  refine ⟨(same 0 (by omega)).symm.trans h.start,pos,?_,?_,?_⟩
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · rw [← same i lt.le,← same _ lt]
      exact h.cop i lt
    rwa [← same _ le_rfl,dest]
  · intro i hi fresh
    have old := prefix_spent (fun j hj => (same j (by omega)).symm) fresh
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · rw [← same i lt.le,← same _ lt] at old
      exact h.fresh i lt old
    rw [← same _ le_rfl,dest] at old
    exact free old
  intro i hi z hz lt cop
  apply prefix_spent (fun j hj => same j (by omega))
  rw [← same i (by omega)] at cop ⊢
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l | rfl
  · rw [← same _ l] at lt
    exact h.least i l z hz lt cop
  rw [dest] at lt
  exact least z hz lt cop
end RatioState
namespace RatioState
open RatioBridge
def Valid : State → Prop
  | .bad => True
  | .good s x r => ∃ b m, Trail b m ∧ History b m s ∧ b m = x ∧
      Checkpoints b m ∧ Reached b m r
theorem begin_valid : Valid (.good 0 1 0) := by
  refine ⟨fun _ => 1,0,⟨rfl,by simp,by simp,by simp,by simp⟩,?_,rfl,
    by simp [Checkpoints],by simp [Reached]⟩
  intro t z hz
  simp [digit,hz.ne']
theorem result_valid {s x y r : ℕ} (h : Valid (.good s x r))
    (eq : seek s x 32 (get s x+1) = y)
    (hy : 0 < y) (hi : y < 8192) (bound : x+y < 2*(r+1)) :
    Valid (.good (put s x y) y r) := by
  obtain ⟨a,m,ha,hist,cur,cuts,fill⟩ := h
  subst x
  obtain ⟨lo,cp,lt,skip⟩ := seek_spec eq hy
  let b := fun i => if i ≤ m then a i else y
  have same (i : ℕ) (le : i ≤ m) : a i = b i := by simp [b,le]
  have dest : b (m+1) = y := by simp [b]
  have pos (i : ℕ) : 0 < b i := by
    unfold b
    split
    · exact ha.pos _
    exact hy
  have free : ¬ Spent a m (a m) y := by
    rw [used_iff ha hist (ha.pos _) hy cp]
    omega
  have least (z : ℕ) (hz : 0 < z) (zy : z < y) (cop : (a m).Coprime z) :
      Spent a m (a m) z := by
    rw [used_iff ha hist (ha.pos _) hz cop]
    rcases le_or_gt z (get s (a m)) with l | g
    · exact Or.inl l
    exact Or.inr (skip z g zy cop)
  have transport {k t : ℕ} (km : k ≤ m) (reach : Reached a k t) :
      Reached b k t := by
    intro z hz small
    obtain ⟨j,hj,e,f⟩ := reach z hz small
    exact ⟨j,hj,(same j (by omega)).symm.trans e,
      by rwa [← same (j+1) (by omega)]⟩
  refine ⟨b,m+1,next_trail ha same pos dest cp free least,
    next_history hist same rfl dest lo hi,dest,?_,?_⟩
  · intro i h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with l | rfl
    · obtain ⟨k,hk,t,re,bd⟩ := cuts i l
      exact ⟨k,hk,t,transport (hk.trans l.le) re,
        by rwa [← same i l.le,← same (i+1) l]⟩
    exact ⟨i,le_rfl,r,transport le_rfl fill,
      by rwa [← same i le_rfl,dest]⟩
  intro z hz small
  obtain ⟨j,hj,e,f⟩ := transport le_rfl fill z hz small
  exact ⟨j,by omega,e,f⟩
theorem step_valid {z : State} (h : Valid z) : Valid (step z) := by
  cases z with
  | bad => trivial
  | good s x r =>
    simp only [step,Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq,
      Nat.add_eq,Nat.mul_eq]
    split_ifs <;> first | trivial |
      exact result_valid h rfl (by omega) (by omega) (by omega)
end RatioState
namespace RatioState
open RatioBridge
theorem fill_spec {s r k : ℕ} (eq : fill s r k = true) :
    ∀ i, 0 < i → i ≤ k → r ≤ i+get s i := by
  induction k with
  | zero => intros; omega
  | succ k ih =>
    rw [fill,Bool.and_eq_true,Nat.ble_eq] at eq
    intro i hi le
    rcases lt_or_eq_of_le le with lt | rfl
    · exact ih eq.2 i hi (by omega)
    exact eq.1
theorem renew_valid {z : State} (h : Valid z) (r : ℕ) :
    Valid (renew r z) := by
  cases z with
  | bad => trivial
  | good s x t =>
    obtain ⟨a,m,ha,hist,cur,cuts,_⟩ := h
    rw [renew,Bool.cond_eq_ite]
    split
    · rename_i eq
      refine ⟨a,m,ha,hist,cur,cuts,?_⟩
      intro i hi lt
      have le := fill_spec eq i hi (by omega)
      obtain ⟨j,hj,e,f⟩ := (hist i (r-i) (by omega)).mp (by omega)
      exact ⟨j,hj,e,by omega⟩
    trivial
theorem moves_valid {z : State} (h : Valid z) (n : ℕ) : Valid (moves n z) := by
  induction n with
  | zero => exact h
  | succ n ih => exact step_valid ih
theorem chunks_valid {z : State} (h : Valid z) (n : ℕ) :
    Valid (chunks n z) := by
  induction n with
  | zero => exact h
  | succ n ih => exact moves_valid ih 64
theorem plan_valid {z : State} (h : Valid z) (p : List (ℕ × ℕ)) :
    Valid (plan p z) := by
  induction p generalizing z with
  | nil => exact h
  | cons hd tl ih =>
    obtain ⟨r,n⟩ := hd
    exact ih (moves_valid (chunks_valid (renew_valid h r) (n/64)) (n%64))
end RatioState
namespace RatioState
open RatioBridge
theorem run_valid {z : State} (h : Valid z) (r n : ℕ) :
    Valid (run z r n) :=
  moves_valid (chunks_valid (renew_valid h r) (n/64)) (n%64)
theorem finish_valid {z : State} {r : ℕ} (h : Valid z)
    (ok : accept (renew r z) = true) : TriangleWitness r := by
  have good := renew_valid h r
  cases z with
  | bad => contradiction
  | good s x t =>
    rw [renew,Bool.cond_eq_ite] at good ok
    split at good
    · obtain ⟨a,m,ha,_,_,cuts,reach⟩ := good
      exact ⟨a,m,ha,cuts,reach⟩
    rename_i miss
    simp [miss,accept] at ok
def more := early ++ [(53,1004),(89,2881),(145,7323)]
def sameState : State → State → Bool
  | .good s x r,.good t y q => s == t && x == y && r == q
  | _,_ => false
theorem exact_eq {a b : State} (h : sameState a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameState]
def pack : State → ℕ × ℕ
  | .good s x _ => (s,x)
  | .bad => (0,0)
def unpack (r : ℕ) (t : ℕ × ℕ) := State.good t.1 t.2 r
def start := plan (more ++ [(265,8262)]) (.good 0 1 0)
theorem checked {a b : State} (h : Valid a)
    (ok : sameState a b = true) : Valid b :=
  (exact_eq ok) ▸ h
def advance (a : State) (n : ℕ) := moves (n%64) (chunks (n/64) a)
theorem advance_ok {a : State} (h : Valid a) (n : ℕ) :
    Valid (advance a n) :=
  moves_valid (chunks_valid h _) _
theorem initial {p : List (ℕ × ℕ)} {b : State}
    (ok : sameState (plan p (.good 0 1 0)) b = true) : Valid b :=
  checked (plan_valid begin_valid p) ok
noncomputable def scan (s x : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) fun _ prev y =>
    let rest := prev (Nat.add y 1)
    Bool.rec (motive := fun _ => ℕ) rest
      (Bool.rec (motive := fun _ => ℕ) y rest (Nat.ble x (get s y)))
      (Nat.beq (Nat.gcd x y) 1)
noncomputable def tick : State → State :=
  State.rec (motive := fun _ => State) .bad fun s x r =>
    let y := scan s x 32 (Nat.add (get s x) 1)
    let t := Bool.rec (motive := fun _ => State) (.good (put s x y) y r)
      .bad (Nat.ble (Nat.mul 2 (Nat.add r 1)) (Nat.add x y))
    let u := Bool.rec (motive := fun _ => State) t .bad (Nat.ble 8192 y)
    Bool.rec (motive := fun _ => State) u .bad (Nat.beq y 0)
noncomputable def walk (n : ℕ) (z : State) : State :=
  Nat.rec (motive := fun _ => State) z (fun _ p => tick p) n
noncomputable def stride (n : ℕ) (z : State) : State :=
  Nat.rec (motive := fun _ => State) z (fun _ p => walk 64 p) n
noncomputable def jump (a : State) (n : ℕ) :=
  walk (n%64) (stride (n/64) a)
theorem bool_step {α : Type} (p q : α) (b : Bool) :
    Bool.rec (motive := fun _ => α) p q b = cond b q p := by
  cases b <;> rfl
theorem scan_eq (s x k y : ℕ) : scan s x k y = seek s x k y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    change Bool.rec (motive := fun _ => ℕ)
      (scan s x k (Nat.add y 1))
      (Bool.rec (motive := fun _ => ℕ) y (scan s x k (Nat.add y 1))
        (Nat.ble x (get s y))) (Nat.beq (Nat.gcd x y) 1) = _
    rw [bool_step,bool_step,ih,seek]
theorem tick_eq (z : State) : tick z = step z := by
  cases z with
  | bad => rfl
  | good s x r => simp only [tick,step,scan_eq,bool_step]
theorem walk_eq (n : ℕ) (a : State) : walk n a = moves n a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change tick (walk k a) = _
    rw [ih,tick_eq,moves]
theorem stride_eq (n : ℕ) (a : State) : stride n a = chunks n a := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change walk 64 (stride k a) = _
    rw [ih,walk_eq,chunks]
theorem jump_eq (a : State) (n : ℕ) : jump a n = advance a n := by
  rw [jump,advance,walk_eq,stride_eq]
theorem next {a b : State} (h : Valid a) (n : ℕ)
    (ok : sameState (jump a n) b = true) : Valid b :=
  checked (advance_ok h n) (by rw [← jump_eq]; exact ok)
theorem restart {a b : State} (h : Valid a) (r n : ℕ)
    (ok : sameState (jump (renew r a) n) b = true) : Valid b :=
  checked (run_valid h r n) (by rw [jump_eq] at ok; exact ok)
end RatioState
namespace RatioState
def s1 := unpack 265 (eval% pack (start))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v1 : Valid s1 :=
  initial (p := more ++ [(265,8262)]) (by decide +kernel)
def s2 := unpack 265 (eval% pack (advance s1 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v2 : Valid s2 :=
  next v1 16000 (by decide +kernel)
def s3 := unpack 265 (eval% pack (advance s2 3583))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v3 : Valid s3 :=
  next v2 3583 (by decide +kernel)
def s4 := unpack 491 (eval% pack (run s3 491 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v4 : Valid s4 :=
  restart v3 491 16000 (by decide +kernel)
def s5 := unpack 491 (eval% pack (advance s4 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v5 : Valid s5 :=
  next v4 16000 (by decide +kernel)
def s6 := unpack 491 (eval% pack (advance s5 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v6 : Valid s6 :=
  next v5 16000 (by decide +kernel)
def s7 := unpack 491 (eval% pack (advance s6 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v7 : Valid s7 :=
  next v6 16000 (by decide +kernel)
def s8 := unpack 491 (eval% pack (advance s7 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v8 : Valid s8 :=
  next v7 16000 (by decide +kernel)
def s9 := unpack 491 (eval% pack (advance s8 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v9 : Valid s9 :=
  next v8 16000 (by decide +kernel)
def s10 := unpack 491 (eval% pack (advance s9 4677))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v10 : Valid s10 :=
  next v9 4677 (by decide +kernel)
def s11 := unpack 941 (eval% pack (run s10 941 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v11 : Valid s11 :=
  restart v10 941 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s12 := unpack 941 (eval% pack (advance s11 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v12 : Valid s12 :=
  next v11 16000 (by decide +kernel)
def s13 := unpack 941 (eval% pack (advance s12 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v13 : Valid s13 :=
  next v12 16000 (by decide +kernel)
def s14 := unpack 941 (eval% pack (advance s13 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v14 : Valid s14 :=
  next v13 16000 (by decide +kernel)
def s15 := unpack 941 (eval% pack (advance s14 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v15 : Valid s15 :=
  next v14 16000 (by decide +kernel)
def s16 := unpack 941 (eval% pack (advance s15 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v16 : Valid s16 :=
  next v15 16000 (by decide +kernel)
def s17 := unpack 941 (eval% pack (advance s16 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v17 : Valid s17 :=
  next v16 16000 (by decide +kernel)
def s18 := unpack 941 (eval% pack (advance s17 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v18 : Valid s18 :=
  next v17 16000 (by decide +kernel)
def s19 := unpack 941 (eval% pack (advance s18 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v19 : Valid s19 :=
  next v18 16000 (by decide +kernel)
def s20 := unpack 941 (eval% pack (advance s19 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v20 : Valid s20 :=
  next v19 16000 (by decide +kernel)
def s21 := unpack 941 (eval% pack (advance s20 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v21 : Valid s21 :=
  next v20 16000 (by decide +kernel)
def s22 := unpack 941 (eval% pack (advance s21 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v22 : Valid s22 :=
  next v21 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s23 := unpack 941 (eval% pack (advance s22 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v23 : Valid s23 :=
  next v22 16000 (by decide +kernel)
def s24 := unpack 941 (eval% pack (advance s23 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v24 : Valid s24 :=
  next v23 16000 (by decide +kernel)
def s25 := unpack 941 (eval% pack (advance s24 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v25 : Valid s25 :=
  next v24 16000 (by decide +kernel)
def s26 := unpack 941 (eval% pack (advance s25 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v26 : Valid s26 :=
  next v25 16000 (by decide +kernel)
def s27 := unpack 941 (eval% pack (advance s26 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v27 : Valid s27 :=
  next v26 16000 (by decide +kernel)
def s28 := unpack 941 (eval% pack (advance s27 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v28 : Valid s28 :=
  next v27 16000 (by decide +kernel)
def s29 := unpack 941 (eval% pack (advance s28 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v29 : Valid s29 :=
  next v28 16000 (by decide +kernel)
def s30 := unpack 941 (eval% pack (advance s29 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v30 : Valid s30 :=
  next v29 16000 (by decide +kernel)
def s31 := unpack 941 (eval% pack (advance s30 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v31 : Valid s31 :=
  next v30 16000 (by decide +kernel)
def s32 := unpack 941 (eval% pack (advance s31 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v32 : Valid s32 :=
  next v31 16000 (by decide +kernel)
def s33 := unpack 941 (eval% pack (advance s32 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v33 : Valid s33 :=
  next v32 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s34 := unpack 941 (eval% pack (advance s33 7079))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v34 : Valid s34 :=
  next v33 7079 (by decide +kernel)
def s35 := unpack 1799 (eval% pack (run s34 1799 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v35 : Valid s35 :=
  restart v34 1799 16000 (by decide +kernel)
def s36 := unpack 1799 (eval% pack (advance s35 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v36 : Valid s36 :=
  next v35 16000 (by decide +kernel)
def s37 := unpack 1799 (eval% pack (advance s36 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v37 : Valid s37 :=
  next v36 16000 (by decide +kernel)
def s38 := unpack 1799 (eval% pack (advance s37 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v38 : Valid s38 :=
  next v37 16000 (by decide +kernel)
def s39 := unpack 1799 (eval% pack (advance s38 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v39 : Valid s39 :=
  next v38 16000 (by decide +kernel)
def s40 := unpack 1799 (eval% pack (advance s39 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v40 : Valid s40 :=
  next v39 16000 (by decide +kernel)
def s41 := unpack 1799 (eval% pack (advance s40 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v41 : Valid s41 :=
  next v40 16000 (by decide +kernel)
def s42 := unpack 1799 (eval% pack (advance s41 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v42 : Valid s42 :=
  next v41 16000 (by decide +kernel)
def s43 := unpack 1799 (eval% pack (advance s42 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v43 : Valid s43 :=
  next v42 16000 (by decide +kernel)
def s44 := unpack 1799 (eval% pack (advance s43 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v44 : Valid s44 :=
  next v43 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s45 := unpack 1799 (eval% pack (advance s44 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v45 : Valid s45 :=
  next v44 16000 (by decide +kernel)
def s46 := unpack 1799 (eval% pack (advance s45 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v46 : Valid s46 :=
  next v45 16000 (by decide +kernel)
def s47 := unpack 1799 (eval% pack (advance s46 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v47 : Valid s47 :=
  next v46 16000 (by decide +kernel)
def s48 := unpack 1799 (eval% pack (advance s47 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v48 : Valid s48 :=
  next v47 16000 (by decide +kernel)
def s49 := unpack 1799 (eval% pack (advance s48 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v49 : Valid s49 :=
  next v48 16000 (by decide +kernel)
def s50 := unpack 1799 (eval% pack (advance s49 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v50 : Valid s50 :=
  next v49 16000 (by decide +kernel)
def s51 := unpack 1799 (eval% pack (advance s50 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v51 : Valid s51 :=
  next v50 16000 (by decide +kernel)
def s52 := unpack 1799 (eval% pack (advance s51 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v52 : Valid s52 :=
  next v51 16000 (by decide +kernel)
def s53 := unpack 1799 (eval% pack (advance s52 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v53 : Valid s53 :=
  next v52 16000 (by decide +kernel)
def s54 := unpack 1799 (eval% pack (advance s53 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v54 : Valid s54 :=
  next v53 16000 (by decide +kernel)
def s55 := unpack 1799 (eval% pack (advance s54 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v55 : Valid s55 :=
  next v54 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s56 := unpack 1799 (eval% pack (advance s55 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v56 : Valid s56 :=
  next v55 16000 (by decide +kernel)
def s57 := unpack 1799 (eval% pack (advance s56 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v57 : Valid s57 :=
  next v56 16000 (by decide +kernel)
def s58 := unpack 1799 (eval% pack (advance s57 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v58 : Valid s58 :=
  next v57 16000 (by decide +kernel)
def s59 := unpack 1799 (eval% pack (advance s58 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v59 : Valid s59 :=
  next v58 16000 (by decide +kernel)
def s60 := unpack 1799 (eval% pack (advance s59 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v60 : Valid s60 :=
  next v59 16000 (by decide +kernel)
def s61 := unpack 1799 (eval% pack (advance s60 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v61 : Valid s61 :=
  next v60 16000 (by decide +kernel)
def s62 := unpack 1799 (eval% pack (advance s61 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v62 : Valid s62 :=
  next v61 16000 (by decide +kernel)
def s63 := unpack 1799 (eval% pack (advance s62 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v63 : Valid s63 :=
  next v62 16000 (by decide +kernel)
def s64 := unpack 1799 (eval% pack (advance s63 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v64 : Valid s64 :=
  next v63 16000 (by decide +kernel)
def s65 := unpack 1799 (eval% pack (advance s64 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v65 : Valid s65 :=
  next v64 16000 (by decide +kernel)
def s66 := unpack 1799 (eval% pack (advance s65 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v66 : Valid s66 :=
  next v65 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s67 := unpack 1799 (eval% pack (advance s66 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v67 : Valid s67 :=
  next v66 16000 (by decide +kernel)
def s68 := unpack 1799 (eval% pack (advance s67 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v68 : Valid s68 :=
  next v67 16000 (by decide +kernel)
def s69 := unpack 1799 (eval% pack (advance s68 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v69 : Valid s69 :=
  next v68 16000 (by decide +kernel)
def s70 := unpack 1799 (eval% pack (advance s69 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v70 : Valid s70 :=
  next v69 16000 (by decide +kernel)
def s71 := unpack 1799 (eval% pack (advance s70 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v71 : Valid s71 :=
  next v70 16000 (by decide +kernel)
def s72 := unpack 1799 (eval% pack (advance s71 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v72 : Valid s72 :=
  next v71 16000 (by decide +kernel)
def s73 := unpack 1799 (eval% pack (advance s72 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v73 : Valid s73 :=
  next v72 16000 (by decide +kernel)
def s74 := unpack 1799 (eval% pack (advance s73 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v74 : Valid s74 :=
  next v73 16000 (by decide +kernel)
def s75 := unpack 1799 (eval% pack (advance s74 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v75 : Valid s75 :=
  next v74 16000 (by decide +kernel)
def s76 := unpack 1799 (eval% pack (advance s75 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v76 : Valid s76 :=
  next v75 16000 (by decide +kernel)
def s77 := unpack 1799 (eval% pack (advance s76 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v77 : Valid s77 :=
  next v76 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s78 := unpack 1799 (eval% pack (advance s77 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v78 : Valid s78 :=
  next v77 16000 (by decide +kernel)
def s79 := unpack 1799 (eval% pack (advance s78 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v79 : Valid s79 :=
  next v78 16000 (by decide +kernel)
def s80 := unpack 1799 (eval% pack (advance s79 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v80 : Valid s80 :=
  next v79 16000 (by decide +kernel)
def s81 := unpack 1799 (eval% pack (advance s80 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v81 : Valid s81 :=
  next v80 16000 (by decide +kernel)
def s82 := unpack 1799 (eval% pack (advance s81 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v82 : Valid s82 :=
  next v81 16000 (by decide +kernel)
def s83 := unpack 1799 (eval% pack (advance s82 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v83 : Valid s83 :=
  next v82 16000 (by decide +kernel)
def s84 := unpack 1799 (eval% pack (advance s83 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v84 : Valid s84 :=
  next v83 16000 (by decide +kernel)
def s85 := unpack 1799 (eval% pack (advance s84 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v85 : Valid s85 :=
  next v84 16000 (by decide +kernel)
def s86 := unpack 1799 (eval% pack (advance s85 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v86 : Valid s86 :=
  next v85 16000 (by decide +kernel)
def s87 := unpack 1799 (eval% pack (advance s86 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v87 : Valid s87 :=
  next v86 16000 (by decide +kernel)
def s88 := unpack 1799 (eval% pack (advance s87 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v88 : Valid s88 :=
  next v87 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s89 := unpack 1799 (eval% pack (advance s88 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v89 : Valid s89 :=
  next v88 16000 (by decide +kernel)
def s90 := unpack 1799 (eval% pack (advance s89 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v90 : Valid s90 :=
  next v89 16000 (by decide +kernel)
def s91 := unpack 1799 (eval% pack (advance s90 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v91 : Valid s91 :=
  next v90 16000 (by decide +kernel)
def s92 := unpack 1799 (eval% pack (advance s91 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v92 : Valid s92 :=
  next v91 16000 (by decide +kernel)
def s93 := unpack 1799 (eval% pack (advance s92 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v93 : Valid s93 :=
  next v92 16000 (by decide +kernel)
def s94 := unpack 1799 (eval% pack (advance s93 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v94 : Valid s94 :=
  next v93 16000 (by decide +kernel)
def s95 := unpack 1799 (eval% pack (advance s94 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v95 : Valid s95 :=
  next v94 16000 (by decide +kernel)
def s96 := unpack 1799 (eval% pack (advance s95 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v96 : Valid s96 :=
  next v95 16000 (by decide +kernel)
def s97 := unpack 1799 (eval% pack (advance s96 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v97 : Valid s97 :=
  next v96 16000 (by decide +kernel)
def s98 := unpack 1799 (eval% pack (advance s97 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v98 : Valid s98 :=
  next v97 16000 (by decide +kernel)
def s99 := unpack 1799 (eval% pack (advance s98 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v99 : Valid s99 :=
  next v98 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s100 := unpack 1799 (eval% pack (advance s99 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v100 : Valid s100 :=
  next v99 16000 (by decide +kernel)
def s101 := unpack 1799 (eval% pack (advance s100 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v101 : Valid s101 :=
  next v100 16000 (by decide +kernel)
def s102 := unpack 1799 (eval% pack (advance s101 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v102 : Valid s102 :=
  next v101 16000 (by decide +kernel)
def s103 := unpack 1799 (eval% pack (advance s102 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v103 : Valid s103 :=
  next v102 16000 (by decide +kernel)
def s104 := unpack 1799 (eval% pack (advance s103 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v104 : Valid s104 :=
  next v103 16000 (by decide +kernel)
def s105 := unpack 1799 (eval% pack (advance s104 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v105 : Valid s105 :=
  next v104 16000 (by decide +kernel)
def s106 := unpack 1799 (eval% pack (advance s105 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v106 : Valid s106 :=
  next v105 16000 (by decide +kernel)
def s107 := unpack 1799 (eval% pack (advance s106 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v107 : Valid s107 :=
  next v106 16000 (by decide +kernel)
def s108 := unpack 1799 (eval% pack (advance s107 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v108 : Valid s108 :=
  next v107 16000 (by decide +kernel)
def s109 := unpack 1799 (eval% pack (advance s108 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v109 : Valid s109 :=
  next v108 16000 (by decide +kernel)
def s110 := unpack 1799 (eval% pack (advance s109 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v110 : Valid s110 :=
  next v109 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s111 := unpack 1799 (eval% pack (advance s110 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v111 : Valid s111 :=
  next v110 16000 (by decide +kernel)
def s112 := unpack 1799 (eval% pack (advance s111 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v112 : Valid s112 :=
  next v111 16000 (by decide +kernel)
def s113 := unpack 1799 (eval% pack (advance s112 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v113 : Valid s113 :=
  next v112 16000 (by decide +kernel)
def s114 := unpack 1799 (eval% pack (advance s113 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v114 : Valid s114 :=
  next v113 16000 (by decide +kernel)
def s115 := unpack 1799 (eval% pack (advance s114 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v115 : Valid s115 :=
  next v114 16000 (by decide +kernel)
def s116 := unpack 1799 (eval% pack (advance s115 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v116 : Valid s116 :=
  next v115 16000 (by decide +kernel)
def s117 := unpack 1799 (eval% pack (advance s116 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v117 : Valid s117 :=
  next v116 16000 (by decide +kernel)
def s118 := unpack 1799 (eval% pack (advance s117 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v118 : Valid s118 :=
  next v117 16000 (by decide +kernel)
def s119 := unpack 1799 (eval% pack (advance s118 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v119 : Valid s119 :=
  next v118 16000 (by decide +kernel)
def s120 := unpack 1799 (eval% pack (advance s119 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v120 : Valid s120 :=
  next v119 16000 (by decide +kernel)
def s121 := unpack 1799 (eval% pack (advance s120 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v121 : Valid s121 :=
  next v120 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s122 := unpack 1799 (eval% pack (advance s121 10061))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v122 : Valid s122 :=
  next v121 10061 (by decide +kernel)
def s123 := unpack 3497 (eval% pack (run s122 3497 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v123 : Valid s123 :=
  restart v122 3497 16000 (by decide +kernel)
def s124 := unpack 3497 (eval% pack (advance s123 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v124 : Valid s124 :=
  next v123 16000 (by decide +kernel)
def s125 := unpack 3497 (eval% pack (advance s124 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v125 : Valid s125 :=
  next v124 16000 (by decide +kernel)
def s126 := unpack 3497 (eval% pack (advance s125 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v126 : Valid s126 :=
  next v125 16000 (by decide +kernel)
def s127 := unpack 3497 (eval% pack (advance s126 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v127 : Valid s127 :=
  next v126 16000 (by decide +kernel)
def s128 := unpack 3497 (eval% pack (advance s127 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v128 : Valid s128 :=
  next v127 16000 (by decide +kernel)
def s129 := unpack 3497 (eval% pack (advance s128 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v129 : Valid s129 :=
  next v128 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s130 := unpack 3497 (eval% pack (advance s129 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v130 : Valid s130 :=
  next v129 16000 (by decide +kernel)
def s131 := unpack 3497 (eval% pack (advance s130 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v131 : Valid s131 :=
  next v130 16000 (by decide +kernel)
def s132 := unpack 3497 (eval% pack (advance s131 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v132 : Valid s132 :=
  next v131 16000 (by decide +kernel)
def s133 := unpack 3497 (eval% pack (advance s132 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v133 : Valid s133 :=
  next v132 16000 (by decide +kernel)
def s134 := unpack 3497 (eval% pack (advance s133 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v134 : Valid s134 :=
  next v133 16000 (by decide +kernel)
def s135 := unpack 3497 (eval% pack (advance s134 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v135 : Valid s135 :=
  next v134 16000 (by decide +kernel)
def s136 := unpack 3497 (eval% pack (advance s135 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v136 : Valid s136 :=
  next v135 16000 (by decide +kernel)
def s137 := unpack 3497 (eval% pack (advance s136 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v137 : Valid s137 :=
  next v136 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s138 := unpack 3497 (eval% pack (advance s137 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v138 : Valid s138 :=
  next v137 16000 (by decide +kernel)
def s139 := unpack 3497 (eval% pack (advance s138 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v139 : Valid s139 :=
  next v138 16000 (by decide +kernel)
def s140 := unpack 3497 (eval% pack (advance s139 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v140 : Valid s140 :=
  next v139 16000 (by decide +kernel)
def s141 := unpack 3497 (eval% pack (advance s140 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v141 : Valid s141 :=
  next v140 16000 (by decide +kernel)
def s142 := unpack 3497 (eval% pack (advance s141 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v142 : Valid s142 :=
  next v141 16000 (by decide +kernel)
def s143 := unpack 3497 (eval% pack (advance s142 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v143 : Valid s143 :=
  next v142 16000 (by decide +kernel)
def s144 := unpack 3497 (eval% pack (advance s143 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v144 : Valid s144 :=
  next v143 16000 (by decide +kernel)
def s145 := unpack 3497 (eval% pack (advance s144 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v145 : Valid s145 :=
  next v144 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s146 := unpack 3497 (eval% pack (advance s145 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v146 : Valid s146 :=
  next v145 16000 (by decide +kernel)
def s147 := unpack 3497 (eval% pack (advance s146 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v147 : Valid s147 :=
  next v146 16000 (by decide +kernel)
def s148 := unpack 3497 (eval% pack (advance s147 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v148 : Valid s148 :=
  next v147 16000 (by decide +kernel)
def s149 := unpack 3497 (eval% pack (advance s148 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v149 : Valid s149 :=
  next v148 16000 (by decide +kernel)
def s150 := unpack 3497 (eval% pack (advance s149 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v150 : Valid s150 :=
  next v149 16000 (by decide +kernel)
def s151 := unpack 3497 (eval% pack (advance s150 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v151 : Valid s151 :=
  next v150 16000 (by decide +kernel)
def s152 := unpack 3497 (eval% pack (advance s151 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v152 : Valid s152 :=
  next v151 16000 (by decide +kernel)
def s153 := unpack 3497 (eval% pack (advance s152 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v153 : Valid s153 :=
  next v152 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s154 := unpack 3497 (eval% pack (advance s153 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v154 : Valid s154 :=
  next v153 16000 (by decide +kernel)
def s155 := unpack 3497 (eval% pack (advance s154 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v155 : Valid s155 :=
  next v154 16000 (by decide +kernel)
def s156 := unpack 3497 (eval% pack (advance s155 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v156 : Valid s156 :=
  next v155 16000 (by decide +kernel)
def s157 := unpack 3497 (eval% pack (advance s156 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v157 : Valid s157 :=
  next v156 16000 (by decide +kernel)
def s158 := unpack 3497 (eval% pack (advance s157 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v158 : Valid s158 :=
  next v157 16000 (by decide +kernel)
def s159 := unpack 3497 (eval% pack (advance s158 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v159 : Valid s159 :=
  next v158 16000 (by decide +kernel)
def s160 := unpack 3497 (eval% pack (advance s159 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v160 : Valid s160 :=
  next v159 16000 (by decide +kernel)
def s161 := unpack 3497 (eval% pack (advance s160 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v161 : Valid s161 :=
  next v160 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s162 := unpack 3497 (eval% pack (advance s161 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v162 : Valid s162 :=
  next v161 16000 (by decide +kernel)
def s163 := unpack 3497 (eval% pack (advance s162 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v163 : Valid s163 :=
  next v162 16000 (by decide +kernel)
def s164 := unpack 3497 (eval% pack (advance s163 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v164 : Valid s164 :=
  next v163 16000 (by decide +kernel)
def s165 := unpack 3497 (eval% pack (advance s164 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v165 : Valid s165 :=
  next v164 16000 (by decide +kernel)
def s166 := unpack 3497 (eval% pack (advance s165 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v166 : Valid s166 :=
  next v165 16000 (by decide +kernel)
def s167 := unpack 3497 (eval% pack (advance s166 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v167 : Valid s167 :=
  next v166 16000 (by decide +kernel)
def s168 := unpack 3497 (eval% pack (advance s167 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v168 : Valid s168 :=
  next v167 16000 (by decide +kernel)
def s169 := unpack 3497 (eval% pack (advance s168 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v169 : Valid s169 :=
  next v168 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s170 := unpack 3497 (eval% pack (advance s169 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v170 : Valid s170 :=
  next v169 16000 (by decide +kernel)
def s171 := unpack 3497 (eval% pack (advance s170 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v171 : Valid s171 :=
  next v170 16000 (by decide +kernel)
def s172 := unpack 3497 (eval% pack (advance s171 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v172 : Valid s172 :=
  next v171 16000 (by decide +kernel)
def s173 := unpack 3497 (eval% pack (advance s172 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v173 : Valid s173 :=
  next v172 16000 (by decide +kernel)
def s174 := unpack 3497 (eval% pack (advance s173 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v174 : Valid s174 :=
  next v173 16000 (by decide +kernel)
def s175 := unpack 3497 (eval% pack (advance s174 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v175 : Valid s175 :=
  next v174 16000 (by decide +kernel)
def s176 := unpack 3497 (eval% pack (advance s175 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v176 : Valid s176 :=
  next v175 16000 (by decide +kernel)
def s177 := unpack 3497 (eval% pack (advance s176 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v177 : Valid s177 :=
  next v176 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s178 := unpack 3497 (eval% pack (advance s177 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v178 : Valid s178 :=
  next v177 16000 (by decide +kernel)
def s179 := unpack 3497 (eval% pack (advance s178 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v179 : Valid s179 :=
  next v178 16000 (by decide +kernel)
def s180 := unpack 3497 (eval% pack (advance s179 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v180 : Valid s180 :=
  next v179 16000 (by decide +kernel)
def s181 := unpack 3497 (eval% pack (advance s180 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v181 : Valid s181 :=
  next v180 16000 (by decide +kernel)
def s182 := unpack 3497 (eval% pack (advance s181 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v182 : Valid s182 :=
  next v181 16000 (by decide +kernel)
def s183 := unpack 3497 (eval% pack (advance s182 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v183 : Valid s183 :=
  next v182 16000 (by decide +kernel)
def s184 := unpack 3497 (eval% pack (advance s183 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v184 : Valid s184 :=
  next v183 16000 (by decide +kernel)
def s185 := unpack 3497 (eval% pack (advance s184 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v185 : Valid s185 :=
  next v184 16000 (by decide +kernel)
end RatioState
namespace RatioState
def s186 := unpack 3497 (eval% pack (advance s185 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v186 : Valid s186 :=
  next v185 16000 (by decide +kernel)
def s187 := unpack 3497 (eval% pack (advance s186 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v187 : Valid s187 :=
  next v186 16000 (by decide +kernel)
def s188 := unpack 3497 (eval% pack (advance s187 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v188 : Valid s188 :=
  next v187 16000 (by decide +kernel)
def s189 := unpack 3497 (eval% pack (advance s188 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v189 : Valid s189 :=
  next v188 16000 (by decide +kernel)
def s190 := unpack 3497 (eval% pack (advance s189 16000))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v190 : Valid s190 :=
  next v189 16000 (by decide +kernel)
def s191 := unpack 3497 (eval% pack (advance s190 1239))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem v191 : Valid s191 :=
  next v190 1239 (by decide +kernel)
open RatioBridge
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem finalCut : accept (renew 4351 s191) = true := by decide +kernel
theorem certified4351 : TriangleWitness 4351 :=
  finish_valid (z := s191) v191 finalCut
end RatioState
namespace RatioBridge
end RatioBridge

theorem OMA.solution : OMA.R_oeis_a067992_R6.H1 := by
  intro b n d x y t0 tp tc tf tl hd hx hy hne hc he hfree hleast small
  exact RatioBridge.triangle_excludes RatioState.certified4351 small ⟨⟨t0, tp, tc, tf, tl⟩, hd, hx, hy, hne, hc, he, hfree, hleast⟩
