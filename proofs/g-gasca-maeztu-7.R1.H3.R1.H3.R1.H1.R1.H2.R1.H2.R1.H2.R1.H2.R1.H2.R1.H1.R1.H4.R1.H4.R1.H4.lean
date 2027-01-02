import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
-- SecondTierMatrix
section
namespace Second.Matrix

def spread (step : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 1 ||| (spread step n <<< step)

def band (m step : Nat) : List Int → Nat
  | [] => 0
  | x :: xs => (m <<< (step*x.toNat)) ||| band m step xs

def vertical (w : Nat) (s : List Int) (t : Int) : Nat :=
  band (spread w w) 1 (s.map (· - t))

def horizontal (w : Nat) (s : List Int) (t : Int) : Nat :=
  band (spread 1 w) w (s.map (· + t))

def diagonal (w : Nat) (t : Int) : Nat :=
  (spread (w+1) w <<< (w*t.toNat)) >>> (w*(-t).toNat)

def bump (m prior : Nat) : List Nat → List Nat
  | [] => []
  | z :: zs => (z ||| (m &&& prior)) :: bump m z zs

def tally (w : Nat) : List Nat → List Nat
  | [] => [0,0,0,0,0,0,0]
  | m :: ms => bump m ((1 <<< (w*w)) - 1) (tally w ms)

def check (w : Nat) (s r k : List Int) : Bool :=
  let masks := (r.map fun t => vertical w s t ||| horizontal w s t ||| diagonal w t) ++
    (k.map fun t => vertical w s t &&& horizontal w s t)
  let deny := vertical w s 0 ||| horizontal w s 0
  let diag := deny ||| diagonal w 0
  let z := tally w masks
  (z.getD 5 0 ||| diag == diag) && (z.getD 6 0 ||| deny == deny)

end Second.Matrix
end

-- SecondTierP59Book
section
namespace Second.P59

abbrev V := Int × Int

def pts : List V := [(0,0),(1,0),(0,1),(-1,4),(0,2),(-1,0)]

def rep : List V := [(-1,0),(0,-1),(1,0),(1,-2),(0,1),(-1,2)]

def lone : List V := [(1,-4),(0,-2),(1,-1),(2,-4),(2,0),(-1,1),(1,-3),(1,1),(-1,4),
  (-2,4),(-1,3),(0,4),(0,2),(1,2),(-2,0),(-1,-1),(0,-4),(-1,-2)]

def dd : List V := (0,0) :: (rep ++ lone)

def sub (u v : V) : V := (u.1-v.1,u.2-v.2)

def pairs (t : V) : List V := pts.filter fun u => pts.any fun v => sub v u == t

def table : Prop :=
  dd.Nodup ∧
  (∀ p ∈ pts, ∀ q ∈ pts, sub p q ∈ dd) ∧
  (∀ t ∈ dd, ∃ p ∈ pts, ∃ q ∈ pts, sub p q = t) ∧
  (∀ t ∈ rep, (pairs t).length = 2) ∧
  (∀ t ∈ lone, (pairs t).length = 1) ∧
  (∀ t ∈ rep, (-t.1,-t.2) ∈ rep) ∧
  (∀ t ∈ lone, (-t.1,-t.2) ∈ lone) ∧
  (∀ t ∈ pts, -1 ≤ t.1 ∧ t.1 ≤ 1 ∧ 0 ≤ t.2 ∧ t.2 ≤ 4) ∧
  (∀ t ∈ dd, -2 ≤ t.1 ∧ t.1 ≤ 2 ∧ -4 ≤ t.2 ∧ t.2 ≤ 4) ∧
  (∀ t ∈ rep, -1 ≤ t.1 ∧ t.1 ≤ 1 ∧ -2 ≤ t.2 ∧ t.2 ≤ 2)

set_option maxHeartbeats 1200000 in
theorem shape : table := by unfold table; decide +kernel

def proj (d n : Int) (u : V) : Int := u.1*d+u.2*n

def radius (d n : Int) := d.natAbs+4*n.natAbs

def width (d n : Int) := 6*radius d n+3

def position (d n : Int) (u : V) := proj d n u + 3*(radius d n : Int)+1

def points (d n : Int) := pts.map (position d n)

def test (d n : Int) : Bool :=
  !(decide ((dd.map (proj d n)).Nodup)) ||
    Matrix.check (width d n) (points d n) (rep.map (proj d n)) (lone.map (proj d n))

def dens : List Int := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def nums : List Int := [-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8]

theorem den_mem (d : Int) (h : 1 ≤ d ∧ d ≤ 14) : d ∈ dens := by
  simp only [dens,List.mem_cons,List.not_mem_nil]
  omega

theorem num_mem (n : Int) (h : -7 ≤ n ∧ n ≤ 8) : n ∈ nums := by
  simp only [nums,List.mem_cons,List.not_mem_nil]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row14 : ∀ n ∈ nums, test 14 n = true := by decide +kernel

end Second.P59
end

-- SecondTierShapes
section
namespace Second.Rect

structure F where
  x : Int
  y : Int
  e : Int
  f : Int
  a : Int
deriving DecidableEq, Inhabited, Repr

instance : Sub F := ⟨fun u v => ⟨u.x - v.x, u.y - v.y, u.e - v.e, u.f - v.f, u.a - v.a⟩⟩

def dd (xs ys : List F) : List F := xs.flatMap fun x => ys.map fun y => x - y

structure Frame where
  x : ℝ
  y : ℝ
  e : ℝ
  g : ℝ
  a : ℝ

noncomputable def atF (p : Frame) (v : F) : ℝ :=
  v.x * p.x + v.y * p.y + v.e * p.e + v.f * p.g + v.a * p.a

end Second.Rect

namespace Second.Charts

open Second.Rect

def triple : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,1,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,2,-1,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨1,0,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨1,-1,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,-1,1,0,0⟩,⟨1,-1,0,0,0⟩]]

def plane : List (List F) := [[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩,⟨0,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨0,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨4,0,0,0,0⟩,⟨-4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-6,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨5,0,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨-4,0,0,0,0⟩,⟨4,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-2,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,3,0,0,0⟩,⟨0,2,0,0,0⟩,⟨0,-3,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,0,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,3,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,-1,0,0,0⟩,⟨1,-1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,2,0,0,0⟩,⟨0,-2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨4,-1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨3,1,0,0,0⟩,⟨2,0,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨1,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-2,2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,-2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,1,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-1,4,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨0,2,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-2,2,0,0,0⟩,⟨2,0,0,0,0⟩,⟨2,-2,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨2,2,0,0,0⟩,⟨2,1,0,0,0⟩,⟨-1,0,0,0,0⟩],[⟨0,0,0,0,0⟩,⟨1,0,0,0,0⟩,⟨0,1,0,0,0⟩,⟨-3,2,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,0,0,0,0⟩]]

def Realised (S : Finset ℝ) (q : List F) : Prop :=
  ∃ p : Frame, ∃ m : ℝ, (∀ z, z ∈ S ↔ ∃ u ∈ q, m + atF p u = z) ∧
    ∀ u ∈ dd q q, ∀ v ∈ dd q q, atF p u = atF p v → u = v

def Small (S : Finset ℝ) : Prop := ∃ q ∈ triple ++ plane, Realised S q

end Second.Charts
namespace Second.Rect
variable (p : Frame)
@[simp] theorem at_sub (v w : F) : atF p (v-w) = atF p v - atF p w := by
  change atF p ⟨v.x-w.x,v.y-w.y,v.e-w.e,v.f-w.f,v.a-w.a⟩ = _
  unfold atF; push_cast; ring
end Second.Rect
namespace Second
open Finset
open scoped Classical
noncomputable section
variable {A B C S : Finset ℝ} {L t a b : ℝ} {w : ℝ → ℝ}
namespace Pairs
def occ (S : Finset ℝ) (t : ℝ) := (S.filter fun s => s+t ∈ S).card
theorem contacts (rich : 3 ≤ ((insert a S).filter fun s => s+t ∈ insert b S).card)
    (few : occ S t < 3) :
    (t ≠ b-a → a+t ∈ S ∨ b-t ∈ S) ∧
    (occ S t < 2 → t ≠ b-a ∧ a+t ∈ S ∧ b-t ∈ S) := by
  let R := (insert a S).filter fun s => s+t ∈ insert b S
  let I := S.filter fun s => s+t ∈ S
  change I.card < 3 at few
  change 3 ≤ R.card at rich
  have sub : R ⊆ I ∪ ({a,b-t} : Finset ℝ) := by
    intro x hx
    obtain ⟨u,v⟩ := mem_filter.mp hx
    rcases mem_insert.mp u with h|h
    · exact mem_union_right _ (mem_insert.mpr (.inl h))
    rcases mem_insert.mp v with k|k
    · exact mem_union_right _ (mem_insert.mpr (.inr (mem_singleton.mpr (eq_sub_of_add_eq k))))
    exact mem_union_left _ (mem_filter.mpr ⟨h,k⟩)
  constructor
  · intro ne
    by_contra! bad
    have le : R ⊆ I := by
      intro x hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      rcases mem_insert.mp u with i|i
      · rcases mem_insert.mp v with j|j
        · exact (ne (by linarith)).elim
        exact (bad.1 (i ▸ j)).elim
      rcases mem_insert.mp v with j|j
      · exact (bad.2 ((eq_sub_of_add_eq j) ▸ i)).elim
      exact mem_filter.mpr ⟨i,j⟩
    have := card_le_card le
    omega
  intro single
  change I.card < 2 at single
  have ub := card_union_le I ({a,b-t} : Finset ℝ)
  have ne : a ≠ b-t := by
    intro bad
    have sm : ({a,b-t} : Finset ℝ) = {a} := by rw [← bad]; ext; simp
    have le := (card_le_card sub).trans ub
    rw [sm,card_singleton] at le
    omega
  rw [card_pair ne] at ub
  have eq := eq_of_subset_of_card_le sub (by omega)
  have ext : ({a,b-t} : Finset ℝ) ⊆ R := by rw [eq]; exact subset_union_right
  have s := (mem_filter.mp (ext (mem_insert_self ..))).2
  have q := (mem_filter.mp (ext (mem_insert_of_mem (mem_singleton_self _)))).1
  exact ⟨fun z => ne (by linarith),
    (mem_insert.mp s).resolve_left (fun e => ne (eq_sub_of_add_eq e)),
    (mem_insert.mp q).resolve_left ne.symm⟩
end Pairs
end
end Second
end

-- SecondTierP59Geometry
section
namespace Second.P59
open Finset
open scoped Classical

def ext (v : V) : Prop := -3 ≤ v.1 ∧ v.1 ≤ 3 ∧ -4 ≤ v.2 ∧ v.2 ≤ 8
def small (v : V) : Prop := -7 ≤ v.1 ∧ v.1 ≤ 7 ∧ -14 ≤ v.2 ∧ v.2 ≤ 14

noncomputable def ev (x y : ℝ) (v : V) : ℝ := v.1*x+v.2*y
def Same (x y : ℝ) (d n : Int) : Prop :=
  ∀ v : V, small v → (ev x y v = 0 ↔ proj d n v = 0)

variable {x y m : ℝ} {d n : Int} {S : Finset ℝ}

theorem same_ratio (hx : x ≠ 0) (hd : d ≠ 0) (h : (d:ℝ)*y = (n:ℝ)*x) :
    Same x y d n := by
  intro v _
  have eq : x*(proj d n v : ℝ) = (d:ℝ)*ev x y v := by
    unfold ev proj
    push_cast
    calc
      _ = (d:ℝ)*(v.1*x)+v.2*((n:ℝ)*x) := by ring
      _ = _ := by rw [← h]; ring
  constructor
  · intro z
    rw [z,mul_zero] at eq
    exact_mod_cast (mul_eq_zero.mp eq).resolve_left hx
  · intro z
    rw [z,Int.cast_zero,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hd)

theorem pick (hx : x ≠ 0) : ∃ d ∈ dens, ∃ n ∈ nums, Same x y d n := by
  by_cases hit : ∃ v : V, small v ∧ v.2 ≠ 0 ∧ ev x y v = 0
  · obtain ⟨v,hv,ne,eq⟩ := hit
    unfold ev at eq
    unfold small at hv
    by_cases pos : 0 < v.2
    · refine ⟨v.2,den_mem _ (by omega),-v.1,num_mem _ (by omega),same_ratio hx ne ?_⟩
      rw [Int.cast_neg,neg_mul]
      linarith
    · refine ⟨-v.2,den_mem _ (by omega),v.1,num_mem _ (by omega),same_ratio hx (by omega) ?_⟩
      rw [Int.cast_neg,neg_mul]
      linarith
  refine ⟨1,den_mem _ (by decide),8,num_mem _ (by decide),?_⟩
  intro v hv
  constructor
  · intro eq
    have z : v.2 = 0 := Classical.byContradiction fun ne => hit ⟨v,hv,ne,eq⟩
    unfold ev at eq
    rw [z,Int.cast_zero,zero_mul,add_zero] at eq
    have nz : v.1 = 0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right hx
    simp [proj,z,nz]
  · unfold small at hv
    unfold proj
    intro eq
    have z : v.2 = 0 := by omega
    have nz : v.1 = 0 := by omega
    simp [ev,z,nz]

theorem ev_sub (x y : ℝ) (u v : V) :
    ev x y (sub u v) = ev x y u - ev x y v := by
  unfold ev sub
  push_cast
  ring

theorem proj_sub (d n : Int) (u v : V) :
    proj d n (sub u v) = proj d n u - proj d n v := by
  simp only [proj,sub,Int.sub_mul]
  omega

theorem pts_ext {u : V} (hu : u ∈ pts) : ext u := by
  have bounds := shape.2.2.2.2.2.2.2.1 u hu
  unfold ext
  omega

theorem ext_sub {u t : V} (hu : u ∈ pts) (ht : t ∈ dd) : ext (sub u t) := by
  have ub := shape.2.2.2.2.2.2.2.1 u hu
  have tb := shape.2.2.2.2.2.2.2.2.1 t ht
  simp only [ext,sub]
  omega

theorem small_sub {u v : V} (hu : ext u) (hv : ext v) : small (sub u v) := by
  unfold ext at hu hv
  simp only [small,sub]
  omega

theorem position_bounds (d n : Int) {u : V} (hu : ext u) :
    0 < position d n u ∧ position d n u < (width d n : Int) := by
  unfold ext at hu
  have bound₁ : (u.1*d).natAbs ≤ 3*d.natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have bound₂ : (u.2*n).natAbs ≤ 8*n.natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold position proj width radius
  omega

theorem points_bounds (d n : Int) :
    ∀ i ∈ points d n, 0 < i ∧ i < (width d n : Int) := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  exact position_bounds _ _ (pts_ext hu)

theorem position_eq (h : Same x y d n) {u v : V} (hu : ext u) (hv : ext v) :
    position d n u = position d n v ↔ ev x y u = ev x y v := by
  have e := h _ (small_sub hu hv)
  rw [ev_sub,proj_sub,sub_eq_zero,sub_eq_zero] at e
  unfold position
  rw [e]
  omega

theorem sv {u v : V} (hu : u ∈ dd) (hv : v ∈ dd) : small (sub u v) := by
  have bounds := shape.2.2.2.2.2.2.2.2.1
  have ub := bounds u hu
  have vb := bounds v hv
  simp only [small,sub]
  omega

theorem proj_faithful (h : Same x y d n)
    (inj : ∀ u ∈ dd, ∀ v ∈ dd, ev x y u = ev x y v → u=v) :
    ∀ u ∈ dd, ∀ v ∈ dd, proj d n u = proj d n v → u=v := by
  intro u hu v hv eq
  apply inj u hu v hv
  have e := h _ (sv hu hv)
  rw [ev_sub,proj_sub,sub_eq_zero,sub_eq_zero] at e
  exact e.mpr eq

def lift (u : V) : Rect.F := ⟨u.1,u.2,0,0,0⟩

theorem convert {S : Finset ℝ} (h : Charts.Realised S (Charts.plane[59]?.getD [])) :
    ∃ x y m : ℝ, x ≠ 0 ∧ (∀ z, z ∈ S ↔ ∃ u ∈ pts, m+ev x y u = z) ∧
      ∀ u ∈ dd, ∀ v ∈ dd, ev x y u = ev x y v → u=v := by
  have same : Charts.plane[59]?.getD [] = pts.map lift := by decide +kernel
  rw [same] at h
  obtain ⟨p,m,hs,inj⟩ := h
  have act (u : V) : Rect.atF p (lift u) = ev p.x p.y u := by simp [lift,Rect.atF,ev]
  have mem (u : V) (hu : u ∈ dd) : lift u ∈ Rect.dd (pts.map lift) (pts.map lift) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := shape.2.2.1 u hu
    exact List.mem_flatMap.mpr ⟨lift a,List.mem_map.mpr ⟨a,ha,rfl⟩,
      List.mem_map.mpr ⟨lift b,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩⟩
  have faithful (u : V) (hu : u ∈ dd) (v : V) (hv : v ∈ dd)
      (he : ev p.x p.y u = ev p.x p.y v) : u=v := by
    have eq := inj (lift u) (mem u hu) (lift v) (mem v hv) (by rw [act,act,he])
    exact congrArg (fun f : Rect.F => (f.x,f.y)) eq
  refine ⟨p.x,p.y,m,?_,?_,faithful⟩
  · intro zero
    have eq := faithful (1,0) (by decide) (0,0) (by decide) (by simp [ev,zero])
    exact (by decide : ((1,0):V) ≠ (0,0)) eq
  · intro z
    rw [hs]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact ⟨v,hv,by rw [act]⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨lift v,List.mem_map.mpr ⟨v,hv,rfl⟩,by rw [act]⟩

end Second.P59
end

-- SecondTierMatrixLogic
section
namespace Second.Matrix

theorem spread_iff (step n i : Nat) :
    (spread step n).testBit i = true ↔ ∃ k < n, i = step*k := by
  induction n generalizing i with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_one_eq_true_iff_self_eq_zero,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨ge,k,hk,eq⟩)
      · exact ⟨0,by omega,by rw [Nat.mul_zero]; exact h⟩
      · exact ⟨k+1,by omega,by rw [Nat.mul_succ]; omega⟩
    · rintro ⟨_|k,hk,eq⟩
      · exact .inl (by simpa using eq)
      · rw [Nat.mul_succ] at eq
        exact .inr ⟨by omega,k,by omega,by omega⟩

theorem band_iff (m step : Nat) (xs : List Int) (i : Nat) :
    (band m step xs).testBit i = true ↔
      ∃ x ∈ xs, ∃ j, m.testBit j = true ∧ i = step*x.toNat+j := by
  induction xs with
  | nil => simp [band]
  | cons x xs ih =>
    rw [band, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨le,h⟩ | ⟨y,hy,j,hj,eq⟩)
      · exact ⟨x,List.mem_cons_self,i-step*x.toNat,h,by omega⟩
      · exact ⟨y,List.mem_cons_of_mem _ hy,j,hj,eq⟩
    · rintro ⟨y,hy,j,hj,eq⟩
      rcases List.mem_cons.mp hy with rfl|hy
      · exact .inl ⟨by omega,by rwa [show i-step*y.toNat = j by omega]⟩
      · exact .inr ⟨y,hy,j,hj,eq⟩

theorem coord {w a b x y : Nat} (ha : a < w) (hx : x < w)
    (h : w*b+a = w*y+x) : a=x ∧ b=y := by
  have same : b=y := by
    by_cases h₁ : b < y
    · have hn := Nat.mul_le_mul_left w (show b+1 ≤ y from h₁)
      rw [Nat.mul_succ] at hn
      omega
    by_cases h₂ : y < b
    · have hn := Nat.mul_le_mul_left w (show y+1 ≤ b from h₂)
      rw [Nat.mul_succ] at hn
      omega
    omega
  rw [same] at h
  exact ⟨Nat.add_left_cancel h,same⟩

theorem vertical_hit {w a b : Nat} {s : List Int} {t : Int} (hb : b < w)
    (h : (a:Int)+t ∈ s) : (vertical w s t).testBit (w*b+a) = true := by
  refine (band_iff ..).mpr ⟨a,List.mem_map.mpr ⟨_,h,by omega⟩,w*b,
    (spread_iff ..).mpr ⟨b,hb,rfl⟩,?_⟩
  rw [Int.toNat_natCast, Nat.one_mul, Nat.add_comm]

theorem horizontal_hit {w a b : Nat} {s : List Int} {t : Int} (ha : a < w)
    (h : (b:Int)-t ∈ s) : (horizontal w s t).testBit (w*b+a) = true := by
  refine (band_iff ..).mpr ⟨b,List.mem_map.mpr ⟨_,h,by omega⟩,a,
    (spread_iff ..).mpr ⟨a,ha,by rw [Nat.one_mul]⟩,?_⟩
  rw [Int.toNat_natCast]

theorem vertical_zero {w a b : Nat} {s : List Int} (ha : a < w)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < (w:Int))
    (hit : (vertical w s 0).testBit (w*b+a) = true) : (a:Int) ∈ s := by
  obtain ⟨x,hx,j,hj,eq⟩ := (band_iff ..).mp hit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,_,rfl⟩ := (spread_iff ..).mp hj
  rw [Nat.one_mul, Nat.add_comm _ (w*k)] at eq
  have bounds := hs v hv
  have id := (coord ha (by omega) eq).1
  rwa [show (a:Int) = v by omega]

theorem horizontal_zero {w a b : Nat} {s : List Int} (ha : a < w)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < (w:Int))
    (hit : (horizontal w s 0).testBit (w*b+a) = true) : (b:Int) ∈ s := by
  obtain ⟨x,hx,j,hj,eq⟩ := (band_iff ..).mp hit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  obtain ⟨k,hk,rfl⟩ := (spread_iff ..).mp hj
  rw [Nat.one_mul] at eq
  have bounds := hs v hv
  have id := (coord ha hk eq).2
  rwa [show (b:Int) = v by omega]

theorem diagonal_hit {w a b : Nat} {t : Int} (ha : a < w)
    (eq : t = (b:Int)-a) : (diagonal w t).testBit (w*b+a) = true := by
  have eq' : w*b + w*(-t).toNat = w*a + w*t.toNat := by
    rw [← Nat.mul_add, ← Nat.mul_add, show b+(-t).toNat = a+t.toNat by omega]
  rw [diagonal, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, spread_iff]
  exact ⟨by omega,a,ha,by rw [Nat.add_mul, Nat.one_mul]; omega⟩

theorem diagonal_zero {w a b : Nat} (ha : a < w)
    (hit : (diagonal w 0).testBit (w*b+a) = true) : a=b := by
  simp only [diagonal, Int.toNat_zero, Int.neg_zero, Nat.mul_zero, Nat.shiftLeft_zero,
    Nat.shiftRight_zero, spread_iff] at hit
  obtain ⟨k,hk,eq⟩ := hit
  rw [Nat.add_mul,Nat.one_mul] at eq
  have h := coord ha hk eq
  omega

theorem bump_length (m prior : Nat) (zs : List Nat) :
    (bump m prior zs).length = zs.length := by
  induction zs generalizing prior with
  | nil => rfl
  | cons _ _ ih => rw [bump, List.length_cons, List.length_cons, ih]

theorem tally_length (w : Nat) (ms : List Nat) : (tally w ms).length = 7 := by
  induction ms with
  | nil => rfl
  | cons _ _ ih => rw [tally, bump_length, ih]

theorem bump_lookup (m prior k : Nat) (zs : List Nat) (hk : k < zs.length) :
    (bump m prior zs).getD k 0 = zs.getD k 0 ||| (m &&& (prior::zs).getD k 0) := by
  induction zs generalizing prior k with
  | nil => simp at hk
  | cons z zs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [bump,List.getD_cons_succ,List.getD_cons_succ,List.getD_cons_succ]
      exact ih _ _ (by simpa using hk)

theorem tally_hit {w i : Nat} (hi : i < w*w) (ms : List Nat) (k : Nat) (hk : k < 7)
    (count : k < (ms.filter fun m => m.testBit i).length) :
    ((tally w ms).getD k 0).testBit i = true := by
  induction ms generalizing k with
  | nil => simp at count
  | cons m ms ih =>
    rw [tally,bump_lookup _ _ _ _ (by rw [tally_length]; exact hk),
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true]
    by_cases hm : m.testBit i = true
    · right
      refine ⟨hm,?_⟩
      rw [List.filter_cons_of_pos (p := fun x : Nat => x.testBit i) hm, List.length_cons] at count
      cases k with
      | zero => rw [List.getD_cons_zero,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
          decide_eq_true_eq]; exact hi
      | succ k =>
        rw [List.getD_cons_succ]
        exact ih k (by omega) (by omega)
    · left
      rw [List.filter_cons_of_neg (p := fun x : Nat => x.testBit i) hm] at count
      exact ih k hk count

end Second.Matrix














namespace Second.Matrix

def repMask (w : Nat) (s : List Int) (t : Int) :=
  vertical w s t ||| horizontal w s t ||| diagonal w t

def loneMask (w : Nat) (s : List Int) (t : Int) :=
  vertical w s t &&& horizontal w s t

def legal (w : Nat) (s r k : List Int) (a b : Nat) : List Int :=
  (r.filter fun t => (repMask w s t).testBit (w*b+a)) ++
    (k.filter fun t => (loneMask w s t).testBit (w*b+a))

theorem legal_rep {w a b : Nat} {s r k : List Int} {t : Int} (ha : a < w) (hb : b < w)
    (ht : t ∈ r) (mem : (a:Int)+t ∈ s ∨ (b:Int)-t ∈ s ∨ t = (b:Int)-a) :
    t ∈ legal w s r k a b := by
  refine List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨ht,?_⟩))
  rw [repMask,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true]
  rcases mem with h|h|h
  · exact .inl (.inl (vertical_hit hb h))
  · exact .inl (.inr (horizontal_hit ha h))
  · exact .inr (diagonal_hit ha h)

theorem legal_lone {w a b : Nat} {s r k : List Int} {t : Int} (ha : a < w) (hb : b < w)
    (ht : t ∈ k) (left : (a:Int)+t ∈ s) (right : (b:Int)-t ∈ s) :
    t ∈ legal w s r k a b := by
  refine List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨ht,?_⟩))
  rw [loneMask,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨vertical_hit hb left,horizontal_hit ha right⟩

theorem legal_bound {w a b : Nat} {s r k : List Int} (ha : a < w) (hb : b < w)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < (w:Int)) (na : (a:Int) ∉ s) (nb : (b:Int) ∉ s)
    (hc : check w s r k = true) :
    (legal w s r k a b).length ≤ 6 ∧ (6 ≤ (legal w s r k a b).length → a=b) := by
  let ms := r.map (repMask w s) ++ k.map (loneMask w s)
  let deny := vertical w s 0 ||| horizontal w s 0
  have idx : w*b+a < w*w := by
    have h := Nat.mul_le_mul_left w (show b+1 ≤ w from hb)
    rw [Nat.mul_succ] at h
    omega
  have len : (legal w s r k a b).length =
      (ms.filter fun m => m.testBit (w*b+a)).length := by
    simp only [legal,ms,List.filter_append,List.filter_map,List.length_append,List.length_map,Function.comp_def]
  have clear : ¬deny.testBit (w*b+a) = true := by
    unfold deny
    rw [Nat.testBit_or, Bool.or_eq_true]
    rintro (h|h)
    · exact na (vertical_zero ha hs h)
    · exact nb (horizontal_zero ha hs h)
  change ((((tally w ms).getD 5 0 ||| (deny ||| diagonal w 0)) == (deny ||| diagonal w 0)) &&
    (((tally w ms).getD 6 0 ||| deny) == deny)) = true at hc
  obtain ⟨h₆,h₇⟩ := Bool.and_eq_true_iff.mp hc
  rw [len]
  constructor
  · apply Nat.le_of_not_gt
    intro count
    have h := tally_hit idx ms 6 (by decide) count
    apply clear
    have eq := congrArg (fun x : Nat => x.testBit (w*b+a)) (eq_of_beq h₇)
    rw [← eq, Nat.testBit_or,h,Bool.true_or]
  · intro count
    have h := tally_hit idx ms 5 (by decide) count
    have eq := congrArg (fun x : Nat => x.testBit (w*b+a)) (eq_of_beq h₆)
    have hit : (deny ||| diagonal w 0).testBit (w*b+a) = true :=
      by rw [← eq, Nat.testBit_or,h,Bool.true_or]
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact diagonal_zero ha (hit.resolve_left clear)

end Second.Matrix
end

-- SecondTierP59Site
section
namespace Second.P59
open Finset
open scoped Classical

def Cover (S : Finset ℝ) (x y m : ℝ) : Prop :=
  ∀ z, z ∈ S ↔ ∃ u ∈ pts, m+ev x y u = z

def Faithful (x y : ℝ) : Prop :=
  ∀ u ∈ dd, ∀ v ∈ dd, ev x y u = ev x y v → u=v

def Site (x y m : ℝ) (d n : Int) (a : ℝ) (i : Nat) : Prop :=
  i < width d n ∧ (i : Int) ∉ points d n ∧
  ((i=0 ∧ ∀ u, ext u → a ≠ m+ev x y u) ∨
    ∃ u, ext u ∧ a=m+ev x y u ∧ (i:Int)=position d n u)

variable {x y m a b : ℝ} {d n : Int} {S : Finset ℝ} {i j : Nat}

theorem site_exists (h : Same x y d n) (hs : Cover S x y m) (ha : a ∉ S) :
    ∃ i, Site x y m d n a i := by
  by_cases active : ∃ u, ext u ∧ a=m+ev x y u
  · obtain ⟨u,hu,eq⟩ := active
    have bounds := position_bounds d n hu
    refine ⟨(position d n u).toNat,by omega,?_,.inr ⟨u,hu,eq,by omega⟩⟩
    intro mem
    obtain ⟨v,hv,evv⟩ := List.mem_map.mp mem
    have same := (position_eq h (pts_ext hv) hu).mp (by omega)
    exact ha ((hs _).mpr ⟨v,hv,by rw [same,← eq]⟩)
  refine ⟨0,by unfold width; omega,?_,.inl ⟨rfl,fun u hu eq => active ⟨u,hu,eq⟩⟩⟩
  intro mem
  have impossible := (points_bounds d n _ mem).1
  omega

theorem at_site (h : Same x y d n) (p : Site x y m d n a i) {u : V}
    (hu : ext u) (eq : a=m+ev x y u) : (i:Int)=position d n u ∧ i≠0 := by
  rcases p.2.2 with ⟨_,absent⟩|⟨v,hv,evv,ix⟩
  · exact (absent u hu eq).elim
  have e := (position_eq h hv hu).mpr (add_left_cancel (evv.symm.trans eq))
  have bounds := position_bounds d n hu
  exact ⟨ix.trans e,by omega⟩

theorem site_eq (h : Same x y d n) (p : Site x y m d n a i) (q : Site x y m d n b i)
    (hi : i ≠ 0) : a=b := by
  obtain ⟨u,hu,eq,iu⟩ := p.2.2.resolve_left (fun x => hi x.1)
  obtain ⟨v,hv,eq',iv⟩ := q.2.2.resolve_left (fun x => hi x.1)
  rw [eq,eq',(position_eq h hu hv).mp (iu.symm.trans iv)]

theorem left_contact (h : Same x y d n) (hs : Cover S x y m) (p : Site x y m d n a i)
    {t : V} (ht : t ∈ dd) (hit : a+ev x y t ∈ S) :
    (i:Int)+proj d n t ∈ points d n ∧ i ≠ 0 := by
  obtain ⟨u,hu,eq⟩ := (hs _).mp hit
  obtain ⟨idx,nz⟩ := at_site h p (ext_sub hu ht) (by rw [ev_sub]; linarith)
  refine ⟨List.mem_map.mpr ⟨u,hu,?_⟩,nz⟩
  rw [idx]
  unfold position
  rw [proj_sub]
  omega

theorem neg_dd {t : V} (ht : t ∈ dd) : (-t.1,-t.2) ∈ dd := by
  obtain ⟨u,hu,v,hv,rfl⟩ := shape.2.2.1 t ht
  have eq : (-(sub u v).1,-(sub u v).2) = sub v u := by
    simp only [sub,Int.neg_sub]
  rw [eq]
  exact shape.2.1 v hv u hu

theorem right_contact (h : Same x y d n) (hs : Cover S x y m) (q : Site x y m d n b j)
    {t : V} (ht : t ∈ dd) (hit : b-ev x y t ∈ S) :
    (j:Int)-proj d n t ∈ points d n ∧ j ≠ 0 := by
  have eq : ev x y (-t.1,-t.2) = -ev x y t := by simp only [ev,Int.cast_neg]; ring
  have eq' : proj d n (-t.1,-t.2) = -proj d n t := by simp only [proj,Int.neg_mul]; omega
  rw [sub_eq_add_neg,← eq] at hit
  rw [sub_eq_add_neg,← eq']
  exact left_contact h hs q (neg_dd ht) hit

theorem edge (h : Same x y d n) (p : Site x y m d n a i) (q : Site x y m d n b j)
    (hi : i ≠ 0) (hj : j ≠ 0) {t : V} (ht : t ∈ rep) (hit : ev x y t = b-a) :
    proj d n t = (j:Int)-i := by
  obtain ⟨u,hu,eu,iu⟩ := p.2.2.resolve_left (fun z => hi z.1)
  obtain ⟨v,hv,evv,iv⟩ := q.2.2.resolve_left (fun z => hj z.1)
  have smallEq : small (sub (sub v u) t) := by
    have bound := shape.2.2.2.2.2.2.2.2.2 t ht
    unfold ext at hu hv
    simp only [small,sub]
    omega
  have linear := (h _ smallEq).mp (by rw [ev_sub,ev_sub]; linarith)
  rw [proj_sub,proj_sub] at linear
  rw [iu,iv]
  unfold position
  omega

theorem occurrence (hs : Cover S x y m) (inj : Faithful x y) {t : V} (ht : t ∈ dd) :
    Pairs.occ S (ev x y t) ≤ (pairs t).length := by
  let f := fun v => m + ev x y v
  have le : (S.filter fun z => z+ev x y t ∈ S) ⊆ (pairs t).toFinset.image f := by
    intro z hz
    obtain ⟨mem₁,mem₂⟩ := mem_filter.mp hz
    obtain ⟨u,hu,eu⟩ := (hs _).mp mem₁
    obtain ⟨v,hv,evv⟩ := (hs _).mp mem₂
    have eq := inj _ (shape.2.1 v hv u hu) t ht (by rw [ev_sub]; linarith)
    refine mem_image.mpr ⟨u,List.mem_toFinset.mpr ?_,eu⟩
    exact List.mem_filter.mpr ⟨hu,List.any_eq_true.mpr ⟨v,hv,beq_iff_eq.mpr eq⟩⟩
  exact (card_le_card le).trans (card_image_le.trans (List.toFinset_card_le _))

theorem label (hs : Cover S x y m) {t : ℝ} (mem : ∃ z ∈ S, z+t ∈ S) :
    ∃ u ∈ dd, ev x y u = t := by
  obtain ⟨z,hz,hit⟩ := mem
  obtain ⟨u,hu,eu⟩ := (hs _).mp hz
  obtain ⟨v,hv,evv⟩ := (hs _).mp hit
  exact ⟨sub v u,shape.2.1 v hv u hu,by rw [ev_sub]; linarith⟩

abbrev palette (d n : Int) (i j : Nat) :=
  Matrix.legal (width d n) (points d n) (rep.map (proj d n)) (lone.map (proj d n)) i j

theorem available (h : Same x y d n) (hs : Cover S x y m) (inj : Faithful x y)
    (p : Site x y m d n a i) (q : Site x y m d n b j)
    {t : ℝ} (nz : t ≠ 0) (mem : ∃ z ∈ S, z+t ∈ S)
    (rich : 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card)
    (anchors : (i≠0 ∧ j≠0) ∨ t≠b-a) :
    (∃ u ∈ dd, proj d n u ∈ palette d n i j ∧ ev x y u=t) ∧ (i≠0 ∨ j≠0) := by
  obtain ⟨u,hu,rfl⟩ := label hs mem
  have le := occurrence hs inj hu
  have split : u ∈ rep ∨ u ∈ lone := by
    rcases List.mem_cons.mp hu with he|he
    · exact (nz (by rw [he]; simp [ev])).elim
    exact List.mem_append.mp he
  rcases split with hr|hk
  · rw [shape.2.2.2.1 u hr] at le
    have entry := Matrix.legal_rep (k := lone.map (proj d n)) (s := points d n)
      p.1 q.1 (List.mem_map.mpr ⟨u,hr,rfl⟩ : proj d n u ∈ rep.map (proj d n))
    by_cases eq : ev x y u = b-a
    · obtain ⟨hi,hj⟩ := anchors.resolve_right (fun e => e eq)
      exact ⟨⟨u,hu,entry (.inr (.inr (edge h p q hi hj hr eq))),rfl⟩,.inl hi⟩
    rcases (Pairs.contacts rich (by omega)).1 eq with ha|hb
    · obtain ⟨l,hi⟩ := left_contact h hs p hu ha
      exact ⟨⟨u,hu,entry (.inl l),rfl⟩,.inl hi⟩
    · obtain ⟨r,hj⟩ := right_contact h hs q hu hb
      exact ⟨⟨u,hu,entry (.inr (.inl r)),rfl⟩,.inr hj⟩
  rw [shape.2.2.2.2.1 u hk] at le
  obtain ⟨_,ha,hb⟩ := (Pairs.contacts rich (by omega)).2 (by omega)
  obtain ⟨l,hi⟩ := left_contact h hs p hu ha
  obtain ⟨r,_⟩ := right_contact h hs q hu hb
  exact ⟨⟨u,hu,Matrix.legal_lone p.1 q.1 (List.mem_map.mpr ⟨u,hk,rfl⟩) l r,rfl⟩,.inl hi⟩

end Second.P59
end

-- SecondTierTransport
section
namespace Second
open Finset
open scoped Classical

def Internal (S : Finset ℝ) (t : ℝ) : Prop := ∃ u ∈ S, u+t ∈ S

/-- The width-two requirement leaves only internal shifts or a pair of
exterior contacts. In the latter case the shift is a translated difference. -/
theorem wide_options {S C : Finset ℝ} {a b L : ℝ}
    (bal : b-a = L+C.sum id)
    (wide : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card) :
    Internal S L ∨ (a+L ∈ S ∧ b-L ∈ S ∧ Internal S (L-C.sum id)) := by
  by_cases direct : Internal S L
  · exact .inl direct
  right
  let R := (insert a S).filter fun z => z+L ∈ insert b S
  have border (z : ℝ) (hz : z ∈ R) : z = a ∨ z+L = b := by
    obtain ⟨inA,inB⟩ := mem_filter.mp hz
    rcases mem_insert.mp inA with h|h
    · exact .inl h
    rcases mem_insert.mp inB with k|k
    · exact .inr k
    exact (direct ⟨z,h,k⟩).elim
  have pair (u v : ℝ) (hu : u ∈ R) (hv : v ∈ R) (ne : u ≠ v) (ua : u = a)
      (vb : v+L = b) : a+L ∈ S ∧ b-L ∈ S ∧ Internal S (L-C.sum id) := by
    have first : a+L ∈ S := by
      rw [← ua]
      exact (mem_insert.mp (mem_filter.mp hu).2).resolve_left (by intro eq; apply ne; linarith)
    have last : b-L ∈ S := by
      rw [show b-L = v by linarith]
      exact (mem_insert.mp (mem_filter.mp hv).1).resolve_left (by intro eq; apply ne; linarith)
    refine ⟨first,last,b-L,last,?_⟩
    rw [show b-L+(L-C.sum id) = a+L by linarith]
    exact first
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp wide
  rcases border u hu with ua|ub <;> rcases border v hv with va|vb
  · exact (ne (ua.trans va.symm)).elim
  · exact pair u v hu hv ne ua vb
  · exact pair v u hv hu ne.symm va ub
  · exact (ne (by linarith)).elim

/-- All displacement labels of the matching are internal when L is.
The seventh displacement is forced by the sum, even when it repeats a label. -/
theorem matching_internal {S C : Finset ℝ} {a b L : ℝ} {w : ℝ → ℝ}
    (ns : S.card = 6) (nc : C.card = 6) (inside : ∀ t ∈ C, Internal S t)
    (ha : a ∉ S) (hb : b ∉ S) (bal : b-a = L+C.sum id)
    (im : (insert a S).image w = insert b S)
    (lab : C ⊆ (insert a S).image fun z => w z-z) (hL : Internal S L) :
    ∀ z ∈ insert a S, Internal S (w z-z) := by
  let A := insert a S
  let f := fun z => w z-z
  have na : A.card = 7 := by rw [show A = insert a S from rfl,card_insert_of_notMem ha,ns]
  have wi : Set.InjOn w ↑A := card_image_iff.mp (by
    change ((insert a S).image w).card = A.card
    rw [im,card_insert_of_notMem hb,ns,na])
  have total : A.sum f = L+C.sum id := by
    calc
      A.sum f = (A.image w).sum id - A.sum id := by
        unfold f
        rw [sum_sub_distrib,sum_image wi]
        rfl
      _ = L+C.sum id := by
        change ((insert a S).image w).sum id - (insert a S).sum id = _
        rw [im,sum_insert hb,sum_insert ha]
        change b + S.sum id - (a + S.sum id) = L+C.sum id
        linarith
  intro z hz
  by_cases h : f z ∈ C
  · exact inside _ h
  have sub : C ⊆ (A.erase z).image f := by
    intro t ht
    obtain ⟨u,hu,eq⟩ := mem_image.mp (lab ht)
    have ne : u ≠ z := by
      intro same
      subst u
      apply h
      change w z-z ∈ C
      rw [eq]
      exact ht
    exact mem_image.mpr ⟨u,mem_erase.mpr ⟨ne,hu⟩,eq⟩
  have n : (A.erase z).card = C.card := by rw [card_erase_of_mem hz,na,nc]
  have eq : C = (A.erase z).image f :=
    eq_of_subset_of_card_le sub (card_image_le.trans n.le)
  have fi : Set.InjOn f ↑(A.erase z) := card_image_iff.mp (by rw [← eq,n])
  have part : (A.erase z).sum f = C.sum id := by rw [eq,sum_image fi]; rfl
  rw [← add_sum_erase _ f hz,part] at total
  change Internal S (f z)
  rw [add_right_cancel total]
  exact hL

def Placement (S C : Finset ℝ) (a b L : ℝ) : Prop :=
  (∃ t ∈ C, Pairs.occ S t < 2 ∧ a+t ∈ S ∧ b-t ∈ S) ∨
  ((∀ t ∈ C, 2 ≤ Pairs.occ S t) ∧
    ((∃ t ∈ C, a+t ∈ S ∨ b-t ∈ S) ∨ (∀ t ∈ C, t = b-a ∨ 3 ≤ Pairs.occ S t)) ∧
    ((Internal S L ∧ (∃ u ∈ insert a S, Internal S (b-u)) ∧
      (∃ v ∈ insert b S, Internal S (v-a))) ∨
      (a+L ∈ S ∧ b-L ∈ S ∧ Internal S (L-C.sum id))))

theorem locate {S C : Finset ℝ} {a b L : ℝ}
    (ns : S.card = 6) (nc : C.card = 6) (inside : ∀ t ∈ C, Internal S t)
    (ha : a ∉ S) (hb : b ∉ S) (bal : b-a = L+C.sum id)
    (wide : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (perm : ∃ w : ℝ → ℝ, (insert a S).image w = insert b S ∧
      C ⊆ (insert a S).image fun z => w z-z)
    (rich : ∀ t ∈ C, 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card) :
    Placement S C a b L := by
  by_cases low : ∃ t ∈ C, Pairs.occ S t < 2
  · obtain ⟨t,ht,few⟩ := low
    exact .inl ⟨t,ht,few,((Pairs.contacts (rich t ht) (by omega)).2 few).2⟩
  right
  refine ⟨fun t ht => le_of_not_gt fun h => low ⟨t,ht,h⟩,?_,?_⟩
  · by_cases hit : ∃ t ∈ C, a+t ∈ S ∨ b-t ∈ S
    · exact .inl hit
    right
    intro t ht
    by_cases eq : t = b-a
    · exact .inl eq
    exact .inr (le_of_not_gt fun h => hit ⟨t,ht,(Pairs.contacts (rich t ht) h).1 eq⟩)
  rcases wide_options bal wide with hL|hL
  · obtain ⟨w,im,lab⟩ := perm
    have all := matching_internal ns nc inside ha hb bal im lab hL
    obtain ⟨u,hu,eq⟩ := mem_image.mp (im.symm ▸ mem_insert_self b S :
      b ∈ (insert a S).image w)
    refine .inl ⟨hL,⟨u,hu,by rw [← eq]; exact all u hu⟩,w a,?_,all a (mem_insert_self ..)⟩
    rw [← im]
    exact mem_image_of_mem w (mem_insert_self ..)
  exact .inr hL

end Second
namespace Second
open Finset Rect Charts
open scoped Classical
def Refuted (Q : List Rect.F) : Prop :=
  ∀ S C : Finset ℝ, S.card = 6 → C.card = 6 → 0 ∉ C →
    (∀ x ∈ C, ∃ s ∈ S, s + x ∈ S) →
    ∀ L K : ℝ, L ≠ 0 → K ≠ 0 →
    ∀ f : ℝ → ℝ, S.image f = C → Set.InjOn f ↑S →
    (∀ s ∈ S, s * (f s + L) = K * f s) →
    ∀ a b : ℝ, a ∉ S → b ∉ S → b - a = L + C.sum id →
    let A := insert a S
    let B := insert b S
    2 ≤ (A.filter fun t => t + L ∈ B).card →
    (∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun t => w t - t) →
    (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t + x ∈ B).card ∧
      ∃ t ∈ A, t + (x + L) ∈ B) →
    Placement S C a b L → Charts.Realised S Q → False

abbrev Raw := Int × Int × Int

def expand (v : Raw) : F := ⟨v.1,v.2.1,v.2.2,0,0⟩

def Realises (S : Finset ℝ) (q : List Raw) : Prop :=
  ∃ x y e m : ℝ,
    (∀ z, z ∈ S ↔ ∃ u ∈ q, m+((u.1:ℝ)*x+(u.2.1:ℝ)*y+(u.2.2:ℝ)*e)=z) ∧
    ∀ a ∈ q, ∀ b ∈ q, ∀ c ∈ q, ∀ d ∈ q,
      ((a.1:ℝ)-b.1)*x+((a.2.1:ℝ)-b.2.1)*y+((a.2.2:ℝ)-b.2.2)*e =
      ((c.1:ℝ)-d.1)*x+((c.2.1:ℝ)-d.2.1)*y+((c.2.2:ℝ)-d.2.2)*e →
      (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2) = (c.1-d.1,c.2.1-d.2.1,c.2.2-d.2.2)

theorem transport {S : Finset ℝ} {q : List Raw} (h : Realises S q) :
    Realised S (q.map expand) := by
  obtain ⟨x,y,e,m,cover,inj⟩ := h
  let p : Frame := ⟨x,y,e,0,0⟩
  have linear (u : Raw) :
      atF p (expand u) = u.1*x+u.2.1*y+u.2.2*e := by
    simp [p, atF, expand]
  refine ⟨p,m,?_,?_⟩
  · intro z
    rw [cover]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨expand u,List.mem_map.mpr ⟨u,hu,rfl⟩,by rw [linear]⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact ⟨v,hv,by rw [linear]⟩
  · intro u hu v hv he
    obtain ⟨a,ha,second⟩ := List.mem_flatMap.mp hu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp second
    obtain ⟨c,hc,fourth⟩ := List.mem_flatMap.mp hv
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp fourth
    obtain ⟨rawa,hxa,rfl⟩ := List.mem_map.mp ha
    obtain ⟨rawb,hxb,rfl⟩ := List.mem_map.mp hb
    obtain ⟨rawc,hxc,rfl⟩ := List.mem_map.mp hc
    obtain ⟨rawd,hxd,rfl⟩ := List.mem_map.mp hd
    rw [at_sub, at_sub, linear, linear, linear, linear] at he
    have eq := inj rawa hxa rawb hxb rawc hxc rawd hxd (by linarith)
    exact congrArg expand eq

def Excludes (qs : List (List Raw)) : Prop :=
  ∀ S C : Finset ℝ, S.card = 6 → C.card = 6 → 0 ∉ C →
    (∀ x ∈ C, ∃ s ∈ S, s + x ∈ S) →
    ∀ L K : ℝ, L ≠ 0 → K ≠ 0 →
    ∀ f : ℝ → ℝ, S.image f = C → Set.InjOn f ↑S →
    (∀ s ∈ S, s * (f s + L) = K * f s) →
    ∀ a b : ℝ, a ∉ S → b ∉ S → b - a = L + C.sum id →
    let A := insert a S
    let B := insert b S
    2 ≤ (A.filter fun t => t + L ∈ B).card →
    (∃ w : ℝ → ℝ, A.image w = B ∧ C ⊆ A.image fun t => w t - t) →
    (∀ x ∈ C, x ≠ -L ∧ 3 ≤ (A.filter fun t => t + x ∈ B).card ∧
      ∃ t ∈ A, t + (x + L) ∈ B) →
    (∃ q ∈ qs, Realises S q) → False

theorem dispatch {ids : List Nat} {w : Nat → List Raw} {table : List (List F)}
    (decodes : ∀ i ∈ ids, (w i).map expand = table[i]?.getD [])
    (proofs : ∀ i ∈ ids, Refuted (table[i]?.getD [])) :
    Excludes (ids.map w) := by
  intro S C ns nc no inside L K ln kn f im inj law a b ha hb bal _A _B wide perm rich hit
  obtain ⟨q,hq,real⟩ := hit
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
  have h := transport real
  rw [decodes i hi] at h
  have loc := locate ns nc inside ha hb bal wide perm (fun t ht => (rich t ht).2.1)
  exact proofs i hi S C ns nc no inside L K ln kn f im inj law a b ha hb bal wide perm rich loc h

end Second
end

-- SecondTierP59Sound
section
namespace Second.P59
open Finset
open scoped Classical

theorem balanced {C : Finset ℝ} (sym : ∀ t ∈ C, -t ∈ C) : C.sum id = 0 := by
  have inj : Set.InjOn (fun t : ℝ => -t) ↑C := fun _ _ _ _ e => neg_injective e
  have eq : C.image (fun t => -t) = C :=
    eq_of_subset_of_card_le (image_subset_iff.mpr sym) (by rw [card_image_iff.mpr inj])
  have sm : C.sum id = -C.sum id := by
    conv => lhs; rw [← eq,sum_image inj]
    exact Finset.sum_neg_distrib (fun x : ℝ => x)
  linarith

theorem anchors {S C : Finset ℝ} {a b x y m L : ℝ} {d n : Int} {i j : Nat}
    (h : Same x y d n) (hs : Cover S x y m) (inj : Faithful x y)
    (p : Site x y m d n a i) (q : Site x y m d n b j)
    (nc : C.card = 6) (nz : 0 ∉ C) (inside : ∀ t ∈ C, ∃ z ∈ S, z+t ∈ S)
    (bal : b-a = L+C.sum id)
    (target : ∀ t ∈ C, t ≠ -L ∧ 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card) :
    (i ≠ 0 ∧ j ≠ 0) ∨ (∀ t ∈ C, t ≠ b-a) := by
  by_cases one : ∃ v ∈ lone, ev x y v ∈ C
  · obtain ⟨v,hv,mem⟩ := one
    have vd : v ∈ dd := List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hv))
    have le := occurrence hs inj vd
    rw [shape.2.2.2.2.1 v hv] at le
    have hit := ((Pairs.contacts (target _ mem).2 (by omega)).2 (by omega)).2
    exact .inl ⟨(left_contact h hs p vd hit.1).2,(right_contact h hs q vd hit.2).2⟩
  have subC : C ⊆ rep.toFinset.image (ev x y) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := label hs (inside t ht)
    rcases List.mem_cons.mp hv with eq|mem
    · exact (nz (by simpa only [eq,ev,Int.cast_zero,zero_mul,add_zero] using ht)).elim
    rcases List.mem_append.mp mem with mem|mem
    · exact mem_image.mpr ⟨v,List.mem_toFinset.mpr mem,rfl⟩
    exact (one ⟨v,mem,ht⟩).elim
  have eq : C = rep.toFinset.image (ev x y) := by
    apply eq_of_subset_of_card_le subC
    rw [nc]
    exact card_image_le.trans (rep.toFinset_card_le.trans (by decide))
  have sym (t : ℝ) (ht : t ∈ C) : -t ∈ C := by
    rw [eq] at ht ⊢
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨(-v.1,-v.2), List.mem_toFinset.mpr
      (shape.2.2.2.2.2.1 v (List.mem_toFinset.mp hv)),by simp only [ev,Int.cast_neg]; ring⟩
  rw [balanced sym,add_zero] at bal
  right
  intro t ht hit
  exact (target _ (sym t ht)).1 (by rw [hit,bal])

theorem reverse_rich {A : Finset ℝ} {t : ℝ}
    (h : 3 ≤ (A.filter fun z => z+t ∈ A).card) :
    3 ≤ (A.filter fun z => z+(-t) ∈ A).card := by
  let B := A.filter fun z => z+t ∈ A
  have inj : Set.InjOn (fun z => z+t) ↑B := fun _ _ _ _ e => add_right_cancel e
  have subB : B.image (fun z => z+t) ⊆ A.filter (fun z => z+(-t) ∈ A) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨mem,hit⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hit,by simpa using mem⟩
  have le := card_le_card subB
  rw [card_image_iff.mpr inj] at le
  exact h.trans le

set_option maxHeartbeats 1000000 in
theorem sound (book : ∀ d ∈ dens, ∀ n ∈ nums, test d n = true) :
    Refuted (Charts.plane[59]?.getD []) := by
  intro S C _ns nc nz inside L K ln _kn f _im _fi _law a b ha hb bal _A _B _wide _perm target _loc r
  obtain ⟨x,y,m,hx,hs,inj⟩ := convert r
  obtain ⟨d,hd,n,hn,h⟩ := pick hx
  obtain ⟨i,p⟩ := site_exists h hs ha
  obtain ⟨j,q⟩ := site_exists h hs hb
  have nd : (dd.map (proj d n)).Nodup := List.Nodup.map_on (proj_faithful h inj) shape.1
  have pass := book d hd n hn
  unfold test at pass
  rw [decide_eq_true nd,Bool.not_true,Bool.false_or] at pass
  have bounds := Matrix.legal_bound p.1 q.1 (fun z hz =>
      ⟨(points_bounds d n z hz).1.le,(points_bounds d n z hz).2⟩) p.2.1 q.2.1 pass
  change (palette d n i j).length ≤ 6 ∧ (6 ≤ (palette d n i j).length → i=j) at bounds
  have alt := anchors h hs inj p q nc nz inside bal (fun t ht => ⟨(target t ht).1,(target t ht).2.1⟩)
  let good := dd.toFinset.filter fun u => proj d n u ∈ palette d n i j
  have bound : (good.image (ev x y)).card ≤ (palette d n i j).length := by
    have fi : Set.InjOn (proj d n) ↑good := by
      intro u hu v hv eq
      exact proj_faithful h inj u (List.mem_toFinset.mp (mem_filter.mp hu).1)
        v (List.mem_toFinset.mp (mem_filter.mp hv).1) eq
    have subg : good.image (proj d n) ⊆ (palette d n i j).toFinset := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact List.mem_toFinset.mpr (mem_filter.mp hv).2
    have count := card_le_card subg
    rw [card_image_iff.mpr fi] at count
    exact card_image_le.trans (count.trans (palette d n i j).toFinset_card_le)
  have includeC (t : ℝ) (ht : t ∈ C) : t ∈ good.image (ev x y) ∧ (i≠0 ∨ j≠0) := by
    obtain ⟨⟨u,hu,legal,eq⟩,some⟩ := available h hs inj p q
      (fun e => nz (e ▸ ht)) (inside t ht) (target t ht).2.1 (alt.imp_right (fun z => z t ht))
    exact ⟨mem_image.mpr ⟨u,mem_filter.mpr ⟨List.mem_toFinset.mpr hu,legal⟩,eq⟩,some⟩
  have eqC : C = good.image (ev x y) :=
    eq_of_subset_of_card_le (fun t ht => (includeC t ht).1) (by rw [nc]; exact bound.trans bounds.1)
  have eqij := bounds.2 (by rw [← eqC,nc] at bound; exact bound)
  subst j
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < C.card by omega)
  have eqab := site_eq h p q ((includeC t ht).2.elim id id)
  subst b
  have sym (z : ℝ) (hz : z ∈ C) : -z ∈ C := by
    have ne : z≠0 := fun e => nz (e ▸ hz)
    have mem : ∃ u ∈ S, u+(-z) ∈ S := by
      obtain ⟨u,hu,hit⟩ := inside z hz
      exact ⟨u+z,hit,by simpa using hu⟩
    obtain ⟨v,hv,legal,eq⟩ := (available h hs inj p q
      (neg_ne_zero.mpr ne) mem (reverse_rich (target z hz).2.1) (.inr (by simpa using ne))).1
    rw [eqC]
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨List.mem_toFinset.mpr hv,legal⟩,eq⟩
  rw [balanced sym] at bal
  exact ln (by linarith)

end Second.P59
end

-- SecondTierP59Rows0
section
namespace Second.P59

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row1 : ∀ n ∈ nums, test 1 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row2 : ∀ n ∈ nums, test 2 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row3 : ∀ n ∈ nums, test 3 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row4 : ∀ n ∈ nums, test 4 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row5 : ∀ n ∈ nums, test 5 n = true := by decide +kernel

end Second.P59
end

-- SecondTierP59Rows1
section
namespace Second.P59

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row6 : ∀ n ∈ nums, test 6 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row7 : ∀ n ∈ nums, test 7 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row8 : ∀ n ∈ nums, test 8 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row9 : ∀ n ∈ nums, test 9 n = true := by decide +kernel

end Second.P59
end

-- SecondTierP59Rows2
section
namespace Second.P59

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row10 : ∀ n ∈ nums, test 10 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row11 : ∀ n ∈ nums, test 11 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row12 : ∀ n ∈ nums, test 12 n = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row13 : ∀ n ∈ nums, test 13 n = true := by decide +kernel

end Second.P59
end

-- SecondTierP59Result
section
namespace Second.P59

theorem all_rows : ∀ d ∈ dens, ∀ n ∈ nums, test d n = true := by
  intro d hd
  simp only [dens,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14

theorem closed : Refuted (Charts.plane[59]?.getD []) := sound all_rows

end Second.P59
end

-- SecondTierClose
section
namespace Second
open Charts
def decodeP (i : Nat) : List Raw := let d : Nat → Int × Int × Int := fun k => let v := ((0x56b4eab89160c34aadaa556d57ab6b115b582adac24ab60ab59115a55aad62d56b1e2b87315c3a4ae1a5570d22b86d55c358ad8bd56e912b74c55ba7aadd2e56ea22b82b55ba54add2356e9ab06ad95ba78add2d56e5aab750d1c3a88e192470e92387151c34a8e1aaa64d1a3876d1c3940e1a3470c5a387311c35a8e1a2470cda3864d1c3488e1b5470d623872d1c3744e9c356e56ab652d59b96ad94256ca1b156d55b2748d5c3 : Nat) >>> ((3*i+k)*7)) &&& 127; (Int.ofNat (v/8)-6,Int.ofNat (v%8)-3,0); [(0,0,0),(1,0,0),(0,1,0),d 0,d 1,d 2]
def idsP : List Nat := [1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 16, 17, 18, 21, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
theorem closeP (h : ∀ i ∈ idsP, Refuted (plane[i]?.getD [])) : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  change Excludes (((List.range 64).filter fun i => (0xfffffffbff273ade : Nat).testBit i).map decodeP)
  have ids : ((List.range 64).filter fun i => (0xfffffffbff273ade : Nat).testBit i) = idsP := by decide +kernel
  rw [ids]
  exact dispatch (ids := idsP) (w := decodeP) (table := plane) (by decide +kernel) h
def decodeT (i : Nat) : List Raw := let d : Nat → Int × Int × Int := fun k => let v := ((0x95a95e96742143742a41641e422413434425134419 : Nat) >>> ((2*i+k)*6)) &&& 63; (Int.ofNat (v/12)-2,Int.ofNat ((v/3)%4)-1,Int.ofNat (v%3)-1); [(0,0,0),(1,0,0),(0,1,0),(0,0,1),d 0,d 1]
def idsT : List Nat := [0, 2, 4, 6, 8, 9, 11, 12, 13]
theorem closeT (h : ∀ i ∈ idsT, Refuted (triple[i]?.getD [])) : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  change Excludes (((List.range 14).filter fun i => (0x3b55 : Nat).testBit i).map decodeT)
  have ids : ((List.range 14).filter fun i => (0x3b55 : Nat).testBit i) = idsT := by decide +kernel
  rw [ids]
  exact dispatch (ids := idsT) (w := decodeT) (table := triple) (by decide +kernel) h
theorem reduce62 (sparse : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1) (five : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3)
    (planar : ∀ i ∈ idsP, Refuted (plane[i]?.getD []))
    (spatial : ∀ i ∈ idsT, Refuted (triple[i]?.getD [])) : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.main sparse (closeT spatial) five (closeP planar)
end Second
end

-- SecondTierP59Leaf
section
namespace Second.P59
open Charts

theorem smaller (p58 : Refuted (plane[58]?.getD [])) (p60 : Refuted (plane[60]?.getD []))
    (p61 : Refuted (plane[61]?.getD [])) (p63 : Refuted (plane[63]?.getD [])) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
  change Excludes (((List.range 64).filter fun i => (0xbc00000000000000 : Nat).testBit i).map decodeP)
  have ids : ((List.range 64).filter fun i => (0xbc00000000000000 : Nat).testBit i) =
      [58,59,60,61,63] := by decide +kernel
  rw [ids]
  refine dispatch (ids := [58,59,60,61,63]) (w := decodeP) (table := plane)
    (by decide +kernel) ?_
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact p58
  · exact closed
  · exact p60
  · exact p61
  · exact p63

end Second.P59
end

-- SecondTierMatrixQuad
section
namespace Second.Matrix

structure Quad where
  a : Nat
  b : Nat
  s0 : Int
  s1 : Int
  s2 : Int
  s3 : Int
deriving Repr, DecidableEq

def place (w : Nat) (e : Quad) := w*e.b+e.a

def cover (w : Nat) : List Quad → Nat
  | [] => 0
  | e :: es => (1 <<< place w e) ||| cover w es

def distinct (a b c d : Int) : Bool :=
  a != b && a != c && a != d && b != c && b != d && c != d

def ratio (x y z t a b c d : Int) : Prop :=
  (z-x)*(t-y)*(c-b)*(d-a) = (z-y)*(t-x)*(c-a)*(d-b)

def lost (w : Nat) (s r k : List Int) (e : Quad) : Bool :=
  let labels := legal w s r k e.a e.b
  (e.a < w) && (e.b < w) &&
  s.contains e.s0 && s.contains e.s1 && s.contains e.s2 && s.contains e.s3 &&
  distinct e.s0 e.s1 e.s2 e.s3 &&
  labels.all fun a => labels.all fun b => labels.all fun c => labels.all fun d =>
    !distinct a b c d ||
      (e.s2-e.s0)*(e.s3-e.s1)*(c-b)*(d-a) != (e.s2-e.s1)*(e.s3-e.s0)*(c-a)*(d-b)

def quadCheck (w : Nat) (s r k : List Int) (es : List Quad) : Bool :=
  let masks := r.map (repMask w s) ++ k.map (loneMask w s)
  let deny := vertical w s 0 ||| horizontal w s 0 ||| cover w es
  let diag := deny ||| diagonal w 0
  let z := tally w masks
  (z.getD 5 0 ||| diag == diag) && (z.getD 6 0 ||| deny == deny) && es.all (lost w s r k)

theorem cover_mem {w i : Nat} {es : List Quad} (hit : (cover w es).testBit i = true) :
    ∃ e ∈ es, i = place w e := by
  induction es with
  | nil => simp [cover] at hit
  | cons e es ih =>
    rw [cover,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
    rcases hit with h | h
    · exact ⟨e,List.mem_cons_self,by omega⟩
    obtain ⟨v,hv,eq⟩ := ih h
    exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩

theorem lost_spec {w : Nat} {s r k : List Int} {e : Quad} (h : lost w s r k e = true) :
    e.a < w ∧ e.b < w ∧
    e.s0 ∈ s ∧ e.s1 ∈ s ∧ e.s2 ∈ s ∧ e.s3 ∈ s ∧
    distinct e.s0 e.s1 e.s2 e.s3 = true ∧
    ∀ a ∈ legal w s r k e.a e.b, ∀ b ∈ legal w s r k e.a e.b,
    ∀ c ∈ legal w s r k e.a e.b, ∀ d ∈ legal w s r k e.a e.b,
    distinct a b c d = true → ¬ratio e.s0 e.s1 e.s2 e.s3 a b c d := by
  simp only [lost,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,h0⟩,h1⟩,h2⟩,h3⟩,hd⟩,ht⟩ := h
  refine ⟨ha,hb,h0,h1,h2,h3,hd,?_⟩
  intro a hA b hB c hC d hD dis eq
  have bad := ht a hA b hB c hC d hD
  unfold ratio at eq
  simp [dis,eq] at bad

theorem or_exception {es : List Quad} {w a b : Nat} {s r k : List Int} (ha : a < w) (hb : b < w)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < (w:Int)) (na : (a:Int) ∉ s) (nb : (b:Int) ∉ s)
    (hc : quadCheck w s r k es = true) :
    ((legal w s r k a b).length ≤ 6 ∧ (6 ≤ (legal w s r k a b).length → a=b)) ∨
      (∃ e ∈ es, e.a=a ∧ e.b=b ∧ lost w s r k e = true) := by
  let ms := r.map (repMask w s) ++ k.map (loneMask w s)
  let deny := vertical w s 0 ||| horizontal w s 0 ||| cover w es
  unfold quadCheck at hc
  obtain ⟨hc,hall⟩ := Bool.and_eq_true_iff.mp hc
  by_cases hit : (cover w es).testBit (w*b+a) = true
  · obtain ⟨e,he,eq⟩ := cover_mem hit
    have good := List.all_eq_true.mp hall e he
    have same := coord ha (lost_spec good).1 eq
    exact .inr ⟨e,he,same.1.symm,same.2.symm,good⟩
  left
  have idx : w*b+a < w*w := by
    have h := Nat.mul_le_mul_left w (show b+1 ≤ w from hb)
    rw [Nat.mul_succ] at h
    omega
  have len : (legal w s r k a b).length =
      (ms.filter fun m => m.testBit (w*b+a)).length := by
    simp only [legal,ms,List.filter_append,List.filter_map,List.length_append,List.length_map,Function.comp_def]
  have clear : ¬deny.testBit (w*b+a) = true := by
    unfold deny
    rw [Nat.testBit_or,Bool.or_eq_true,or_iff_left hit,Nat.testBit_or,Bool.or_eq_true]
    rintro (h|h)
    · exact na (vertical_zero ha hs h)
    · exact nb (horizontal_zero ha hs h)
  change ((((tally w ms).getD 5 0 ||| (deny ||| diagonal w 0)) == (deny ||| diagonal w 0)) &&
    (((tally w ms).getD 6 0 ||| deny) == deny)) = true at hc
  obtain ⟨h₆,h₇⟩ := Bool.and_eq_true_iff.mp hc
  rw [len]
  constructor
  · apply Nat.le_of_not_gt
    intro count
    have h := tally_hit idx ms 6 (by decide) count
    apply clear
    have eq := congrArg (fun x : Nat => x.testBit (w*b+a)) (eq_of_beq h₇)
    rw [← eq, Nat.testBit_or,h,Bool.true_or]
  · intro count
    have h := tally_hit idx ms 5 (by decide) count
    have eq := congrArg (fun x : Nat => x.testBit (w*b+a)) (eq_of_beq h₆)
    have hit : (deny ||| diagonal w 0).testBit (w*b+a) = true :=
      by rw [← eq, Nat.testBit_or,h,Bool.true_or]
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact diagonal_zero ha (hit.resolve_left clear)

end Second.Matrix
end

-- SecondTierP61Book
section
namespace Second.P61

abbrev V := Int × Int

def pts : List V := [(0, 0), (1, 0), (0, 1), (-2, 2), (2, 0), (2, -2)]

def rep : List V := [(-1, 0), (2, -2), (-2, 2), (1, 0), (2, -1), (-2, 1)]

def lone : List V := [(0, -1), (-2, 0), (1, -1), (3, -2), (-1, 2), (0, 1), (-1, 1), (-2, 3), (-3, 2), (-4, 2), (-4, 4), (2, 0), (4, -2), (0, 2), (1, -2), (2, -3), (4, -4), (0, -2)]

def dd : List V := (0,0) :: (rep ++ lone)

def sub (u v : V) : V := (u.1-v.1,u.2-v.2)

def pairs (t : V) : List V := pts.filter fun u => pts.any fun v => sub v u == t

def table : Prop :=
  dd.Nodup ∧
  (∀ p ∈ pts, ∀ q ∈ pts, sub p q ∈ dd) ∧
  (∀ t ∈ dd, ∃ p ∈ pts, ∃ q ∈ pts, sub p q = t) ∧
  (∀ t ∈ rep, (pairs t).length = 2) ∧
  (∀ t ∈ lone, (pairs t).length = 1) ∧
  (∀ t ∈ rep, (-t.1,-t.2) ∈ rep) ∧
  (∀ t ∈ lone, (-t.1,-t.2) ∈ lone) ∧
  (∀ t ∈ pts, -2 ≤ t.1 ∧ t.1 ≤ 2 ∧ -2 ≤ t.2 ∧ t.2 ≤ 2) ∧
  (∀ t ∈ dd, -4 ≤ t.1 ∧ t.1 ≤ 4 ∧ -4 ≤ t.2 ∧ t.2 ≤ 4) ∧
  (∀ t ∈ rep, -2 ≤ t.1 ∧ t.1 ≤ 2 ∧ -2 ≤ t.2 ∧ t.2 ≤ 2)

set_option maxHeartbeats 1200000 in
theorem shape : table := by unfold table; decide +kernel

def proj (d n : Int) (u : V) : Int := u.1*d+u.2*n

def radius (d n : Int) := 2*d.natAbs+2*n.natAbs

def width (d n : Int) := 6*radius d n+3

def position (d n : Int) (u : V) := proj d n u + 3*(radius d n : Int)+1

def points (d n : Int) := pts.map (position d n)

def holes (d n : Int) : List Matrix.Quad :=
  if d == 1 && n == -3 then [⟨20,28,25,26,22,17⟩,⟨23,28,25,26,22,17⟩,⟨28,20,25,26,22,17⟩,⟨28,23,25,26,22,17⟩] else
  if d == 1 && n == 5 then [⟨35,36,37,38,42,45⟩,⟨36,35,37,38,42,45⟩,⟨36,44,37,38,42,45⟩,⟨40,43,37,38,42,45⟩,⟨43,40,37,38,42,45⟩,⟨44,36,37,38,42,45⟩] else
  if d == 2 && n == -6 then [⟨39,55,49,51,43,33⟩,⟨45,55,49,51,43,33⟩,⟨55,39,49,51,43,33⟩,⟨55,45,49,51,43,33⟩] else
  if d == 2 && n == 10 then [⟨69,71,73,75,83,89⟩,⟨71,69,73,75,83,89⟩,⟨71,87,73,75,83,89⟩,⟨79,85,73,75,83,89⟩,⟨85,79,73,75,83,89⟩,⟨87,71,73,75,83,89⟩] else
  if d == 3 && n == -9 then [⟨58,82,73,76,64,49⟩,⟨67,82,73,76,64,49⟩,⟨82,58,73,76,64,49⟩,⟨82,67,73,76,64,49⟩] else
  if d == 3 && n == 7 then [⟨62,70,61,64,68,69⟩,⟨63,66,61,64,68,69⟩,⟨66,63,61,64,68,69⟩,⟨70,62,61,64,68,69⟩] else
  if d == 3 && n == 15 then [⟨103,106,109,112,124,133⟩,⟨106,103,109,112,124,133⟩,⟨106,130,109,112,124,133⟩,⟨118,127,109,112,124,133⟩,⟨127,118,109,112,124,133⟩,⟨130,106,109,112,124,133⟩] else
  if d == 4 && n == -12 then [⟨77,109,97,101,85,65⟩,⟨89,109,97,101,85,65⟩,⟨109,77,97,101,85,65⟩,⟨109,89,97,101,85,65⟩] else
  if d == 5 && n == 7 then [⟨71,75,73,78,83,69⟩,⟨72,81,73,78,80,69⟩,⟨72,84,73,78,80,77⟩,⟨74,79,73,78,80,83⟩,⟨74,82,73,78,80,83⟩,⟨75,71,73,78,83,69⟩,⟨76,79,73,78,80,69⟩,⟨79,74,73,78,80,83⟩,⟨79,76,73,78,80,69⟩,⟨81,72,73,78,80,69⟩,⟨81,82,73,78,80,77⟩,⟨82,74,73,78,80,83⟩,⟨82,81,73,78,80,77⟩,⟨84,72,73,78,80,77⟩] else
  if d == 5 && n == 8 then [⟨77,83,79,84,87,85⟩,⟨83,77,79,84,87,85⟩] else
  if d == 6 && n == 14 then [⟨123,139,121,127,135,137⟩,⟨125,131,121,127,135,137⟩,⟨131,125,121,127,135,137⟩,⟨139,123,121,127,135,137⟩] else
  if d == 7 && n == 8 then [⟨95,101,91,98,99,89⟩,⟨101,95,91,98,99,89⟩] else
  if d == 10 && n == 14 then [⟨141,149,145,155,165,137⟩,⟨143,161,145,155,159,137⟩,⟨143,167,145,155,159,153⟩,⟨147,157,145,155,159,165⟩,⟨147,163,145,155,159,165⟩,⟨149,141,145,155,165,137⟩,⟨151,157,145,155,159,137⟩,⟨157,147,145,155,159,165⟩,⟨157,151,145,155,159,137⟩,⟨161,143,145,155,159,137⟩,⟨161,163,145,155,159,153⟩,⟨163,147,145,155,159,165⟩,⟨163,161,145,155,159,153⟩,⟨167,143,145,155,159,153⟩] else
  []

def test (d n : Int) : Bool :=
  !(decide ((dd.map (proj d n)).Nodup)) ||
    Matrix.quadCheck (width d n) (points d n) (rep.map (proj d n)) (lone.map (proj d n)) (holes d n)

def dens : List Int := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]
def nums : List Int := [-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

theorem den_mem (d : Int) (h : 1 ≤ d ∧ d ≤ 14) : d ∈ dens := by
  simp only [dens,List.mem_cons,List.not_mem_nil]
  omega

theorem num_mem (n : Int) (h : -14 ≤ n ∧ n ≤ 15) : n ∈ nums := by
  simp only [nums,List.mem_cons,List.not_mem_nil]
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row14 : ∀ n ∈ nums, test 14 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Geometry
section
namespace Second.P61
open Finset
open scoped Classical

def ext (v : V) : Prop := -6 ≤ v.1 ∧ v.1 ≤ 6 ∧ -6 ≤ v.2 ∧ v.2 ≤ 6
def small (v : V) : Prop := -14 ≤ v.1 ∧ v.1 ≤ 14 ∧ -14 ≤ v.2 ∧ v.2 ≤ 14

noncomputable def ev (x y : ℝ) (v : V) : ℝ := v.1*x+v.2*y
def Same (x y : ℝ) (d n : Int) : Prop :=
  ∀ v : V, small v → (ev x y v = 0 ↔ proj d n v = 0)

variable {x y m : ℝ} {d n : Int} {S : Finset ℝ}

theorem same_ratio (hx : x ≠ 0) (hd : d ≠ 0) (h : (d:ℝ)*y = (n:ℝ)*x) :
    Same x y d n := by
  intro v _
  have eq : x*(proj d n v : ℝ) = (d:ℝ)*ev x y v := by
    unfold ev proj
    push_cast
    calc
      _ = (d:ℝ)*(v.1*x)+v.2*((n:ℝ)*x) := by ring
      _ = _ := by rw [← h]; ring
  constructor
  · intro z
    rw [z,mul_zero] at eq
    exact_mod_cast (mul_eq_zero.mp eq).resolve_left hx
  · intro z
    rw [z,Int.cast_zero,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hd)

theorem pick (hx : x ≠ 0) : ∃ d ∈ dens, ∃ n ∈ nums, Same x y d n ∧ d ≠ 0 ∧
    ((d:ℝ)*y = (n:ℝ)*x ∨ holes d n = []) := by
  by_cases hit : ∃ v : V, small v ∧ v.2 ≠ 0 ∧ ev x y v = 0
  · obtain ⟨v,hv,ne,eq⟩ := hit
    unfold ev at eq
    unfold small at hv
    by_cases pos : 0 < v.2
    · have e : (v.2:ℝ)*y = ((-v.1:Int):ℝ)*x := by rw [Int.cast_neg,neg_mul]; linarith
      exact ⟨v.2,den_mem _ (by omega),-v.1,num_mem _ (by omega),same_ratio hx ne e,ne,.inl e⟩
    · have e : ((-v.2:Int):ℝ)*y = (v.1:ℝ)*x := by rw [Int.cast_neg,neg_mul]; linarith
      have dne : -v.2 ≠ 0 := by omega
      exact ⟨-v.2,den_mem _ (by omega),v.1,num_mem _ (by omega),same_ratio hx dne e,dne,.inl e⟩
  refine ⟨1,den_mem _ (by decide),15,num_mem _ (by decide),?_,by decide,.inr (by decide +kernel)⟩
  intro v hv
  constructor
  · intro eq
    have z : v.2 = 0 := Classical.byContradiction fun ne => hit ⟨v,hv,ne,eq⟩
    unfold ev at eq
    rw [z,Int.cast_zero,zero_mul,add_zero] at eq
    have nz : v.1 = 0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right hx
    simp [proj,z,nz]
  · unfold small at hv
    unfold proj
    intro eq
    have z : v.2 = 0 := by omega
    have nz : v.1 = 0 := by omega
    simp [ev,z,nz]

theorem ev_sub (x y : ℝ) (u v : V) :
    ev x y (sub u v) = ev x y u - ev x y v := by
  unfold ev sub
  push_cast
  ring

theorem proj_sub (d n : Int) (u v : V) :
    proj d n (sub u v) = proj d n u - proj d n v := by
  simp only [proj,sub,Int.sub_mul]
  omega

theorem pts_ext {u : V} (hu : u ∈ pts) : ext u := by
  have bounds := shape.2.2.2.2.2.2.2.1 u hu
  unfold ext
  omega

theorem ext_sub {u t : V} (hu : u ∈ pts) (ht : t ∈ dd) : ext (sub u t) := by
  have ub := shape.2.2.2.2.2.2.2.1 u hu
  have tb := shape.2.2.2.2.2.2.2.2.1 t ht
  simp only [ext,sub]
  omega

theorem small_sub {u v : V} (hu : ext u) (hv : ext v) : small (sub u v) := by
  unfold ext at hu hv
  simp only [small,sub]
  omega

theorem position_bounds (d n : Int) {u : V} (hu : ext u) :
    0 < position d n u ∧ position d n u < (width d n : Int) := by
  unfold ext at hu
  have bound₁ : (u.1*d).natAbs ≤ 6*d.natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have bound₂ : (u.2*n).natAbs ≤ 6*n.natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold position proj width radius
  omega

theorem points_bounds (d n : Int) :
    ∀ i ∈ points d n, 0 < i ∧ i < (width d n : Int) := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  exact position_bounds _ _ (pts_ext hu)

theorem position_eq (h : Same x y d n) {u v : V} (hu : ext u) (hv : ext v) :
    position d n u = position d n v ↔ ev x y u = ev x y v := by
  have e := h _ (small_sub hu hv)
  rw [ev_sub,proj_sub,sub_eq_zero,sub_eq_zero] at e
  unfold position
  rw [e]
  omega

theorem sv {u v : V} (hu : u ∈ dd) (hv : v ∈ dd) : small (sub u v) := by
  have bounds := shape.2.2.2.2.2.2.2.2.1
  have ub := bounds u hu
  have vb := bounds v hv
  simp only [small,sub]
  omega

theorem proj_faithful (h : Same x y d n)
    (inj : ∀ u ∈ dd, ∀ v ∈ dd, ev x y u = ev x y v → u=v) :
    ∀ u ∈ dd, ∀ v ∈ dd, proj d n u = proj d n v → u=v := by
  intro u hu v hv eq
  apply inj u hu v hv
  have e := h _ (sv hu hv)
  rw [ev_sub,proj_sub,sub_eq_zero,sub_eq_zero] at e
  exact e.mpr eq

def lift (u : V) : Rect.F := ⟨u.1,u.2,0,0,0⟩

theorem convert {S : Finset ℝ} (h : Charts.Realised S (Charts.plane[61]?.getD [])) :
    ∃ x y m : ℝ, x ≠ 0 ∧ (∀ z, z ∈ S ↔ ∃ u ∈ pts, m+ev x y u = z) ∧
      ∀ u ∈ dd, ∀ v ∈ dd, ev x y u = ev x y v → u=v := by
  have same : Charts.plane[61]?.getD [] = pts.map lift := by decide +kernel
  rw [same] at h
  obtain ⟨p,m,hs,inj⟩ := h
  have act (u : V) : Rect.atF p (lift u) = ev p.x p.y u := by simp [lift,Rect.atF,ev]
  have mem (u : V) (hu : u ∈ dd) : lift u ∈ Rect.dd (pts.map lift) (pts.map lift) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := shape.2.2.1 u hu
    exact List.mem_flatMap.mpr ⟨lift a,List.mem_map.mpr ⟨a,ha,rfl⟩,
      List.mem_map.mpr ⟨lift b,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩⟩
  have faithful (u : V) (hu : u ∈ dd) (v : V) (hv : v ∈ dd)
      (he : ev p.x p.y u = ev p.x p.y v) : u=v := by
    have eq := inj (lift u) (mem u hu) (lift v) (mem v hv) (by rw [act,act,he])
    exact congrArg (fun f : Rect.F => (f.x,f.y)) eq
  refine ⟨p.x,p.y,m,?_,?_,faithful⟩
  · intro zero
    have eq := faithful (1,0) (by decide) (0,0) (by decide) (by simp [ev,zero])
    exact (by decide : ((1,0):V) ≠ (0,0)) eq
  · intro z
    rw [hs]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact ⟨v,hv,by rw [act]⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨lift v,List.mem_map.mpr ⟨v,hv,rfl⟩,by rw [act]⟩

end Second.P61
end

-- SecondTierP61Site
section
namespace Second.P61
open Finset
open scoped Classical

def Cover (S : Finset ℝ) (x y m : ℝ) : Prop :=
  ∀ z, z ∈ S ↔ ∃ u ∈ pts, m+ev x y u = z

def Faithful (x y : ℝ) : Prop :=
  ∀ u ∈ dd, ∀ v ∈ dd, ev x y u = ev x y v → u=v

def Site (x y m : ℝ) (d n : Int) (a : ℝ) (i : Nat) : Prop :=
  i < width d n ∧ (i : Int) ∉ points d n ∧
  ((i=0 ∧ ∀ u, ext u → a ≠ m+ev x y u) ∨
    ∃ u, ext u ∧ a=m+ev x y u ∧ (i:Int)=position d n u)

variable {x y m a b : ℝ} {d n : Int} {S : Finset ℝ} {i j : Nat}

theorem site_exists (h : Same x y d n) (hs : Cover S x y m) (ha : a ∉ S) :
    ∃ i, Site x y m d n a i := by
  by_cases active : ∃ u, ext u ∧ a=m+ev x y u
  · obtain ⟨u,hu,eq⟩ := active
    have bounds := position_bounds d n hu
    refine ⟨(position d n u).toNat,by omega,?_,.inr ⟨u,hu,eq,by omega⟩⟩
    intro mem
    obtain ⟨v,hv,evv⟩ := List.mem_map.mp mem
    have same := (position_eq h (pts_ext hv) hu).mp (by omega)
    exact ha ((hs _).mpr ⟨v,hv,by rw [same,← eq]⟩)
  refine ⟨0,by unfold width; omega,?_,.inl ⟨rfl,fun u hu eq => active ⟨u,hu,eq⟩⟩⟩
  intro mem
  have impossible := (points_bounds d n _ mem).1
  omega

theorem at_site (h : Same x y d n) (p : Site x y m d n a i) {u : V}
    (hu : ext u) (eq : a=m+ev x y u) : (i:Int)=position d n u ∧ i≠0 := by
  rcases p.2.2 with ⟨_,absent⟩|⟨v,hv,evv,ix⟩
  · exact (absent u hu eq).elim
  have e := (position_eq h hv hu).mpr (add_left_cancel (evv.symm.trans eq))
  have bounds := position_bounds d n hu
  exact ⟨ix.trans e,by omega⟩

theorem site_eq (h : Same x y d n) (p : Site x y m d n a i) (q : Site x y m d n b i)
    (hi : i ≠ 0) : a=b := by
  obtain ⟨u,hu,eq,iu⟩ := p.2.2.resolve_left (fun x => hi x.1)
  obtain ⟨v,hv,eq',iv⟩ := q.2.2.resolve_left (fun x => hi x.1)
  rw [eq,eq',(position_eq h hu hv).mp (iu.symm.trans iv)]

theorem left_contact (h : Same x y d n) (hs : Cover S x y m) (p : Site x y m d n a i)
    {t : V} (ht : t ∈ dd) (hit : a+ev x y t ∈ S) :
    (i:Int)+proj d n t ∈ points d n ∧ i ≠ 0 := by
  obtain ⟨u,hu,eq⟩ := (hs _).mp hit
  obtain ⟨idx,nz⟩ := at_site h p (ext_sub hu ht) (by rw [ev_sub]; linarith)
  refine ⟨List.mem_map.mpr ⟨u,hu,?_⟩,nz⟩
  rw [idx]
  unfold position
  rw [proj_sub]
  omega

theorem neg_dd {t : V} (ht : t ∈ dd) : (-t.1,-t.2) ∈ dd := by
  obtain ⟨u,hu,v,hv,rfl⟩ := shape.2.2.1 t ht
  have eq : (-(sub u v).1,-(sub u v).2) = sub v u := by
    simp only [sub,Int.neg_sub]
  rw [eq]
  exact shape.2.1 v hv u hu

theorem right_contact (h : Same x y d n) (hs : Cover S x y m) (q : Site x y m d n b j)
    {t : V} (ht : t ∈ dd) (hit : b-ev x y t ∈ S) :
    (j:Int)-proj d n t ∈ points d n ∧ j ≠ 0 := by
  have eq : ev x y (-t.1,-t.2) = -ev x y t := by simp only [ev,Int.cast_neg]; ring
  have eq' : proj d n (-t.1,-t.2) = -proj d n t := by simp only [proj,Int.neg_mul]; omega
  rw [sub_eq_add_neg,← eq] at hit
  rw [sub_eq_add_neg,← eq']
  exact left_contact h hs q (neg_dd ht) hit

theorem edge (h : Same x y d n) (p : Site x y m d n a i) (q : Site x y m d n b j)
    (hi : i ≠ 0) (hj : j ≠ 0) {t : V} (ht : t ∈ rep) (hit : ev x y t = b-a) :
    proj d n t = (j:Int)-i := by
  obtain ⟨u,hu,eu,iu⟩ := p.2.2.resolve_left (fun z => hi z.1)
  obtain ⟨v,hv,evv,iv⟩ := q.2.2.resolve_left (fun z => hj z.1)
  have smallEq : small (sub (sub v u) t) := by
    have bound := shape.2.2.2.2.2.2.2.2.2 t ht
    unfold ext at hu hv
    simp only [small,sub]
    omega
  have linear := (h _ smallEq).mp (by rw [ev_sub,ev_sub]; linarith)
  rw [proj_sub,proj_sub] at linear
  rw [iu,iv]
  unfold position
  omega

theorem occurrence (hs : Cover S x y m) (inj : Faithful x y) {t : V} (ht : t ∈ dd) :
    Pairs.occ S (ev x y t) ≤ (pairs t).length := by
  let f := fun v => m + ev x y v
  have le : (S.filter fun z => z+ev x y t ∈ S) ⊆ (pairs t).toFinset.image f := by
    intro z hz
    obtain ⟨mem₁,mem₂⟩ := mem_filter.mp hz
    obtain ⟨u,hu,eu⟩ := (hs _).mp mem₁
    obtain ⟨v,hv,evv⟩ := (hs _).mp mem₂
    have eq := inj _ (shape.2.1 v hv u hu) t ht (by rw [ev_sub]; linarith)
    refine mem_image.mpr ⟨u,List.mem_toFinset.mpr ?_,eu⟩
    exact List.mem_filter.mpr ⟨hu,List.any_eq_true.mpr ⟨v,hv,beq_iff_eq.mpr eq⟩⟩
  exact (card_le_card le).trans (card_image_le.trans (List.toFinset_card_le _))

theorem label (hs : Cover S x y m) {t : ℝ} (mem : ∃ z ∈ S, z+t ∈ S) :
    ∃ u ∈ dd, ev x y u = t := by
  obtain ⟨z,hz,hit⟩ := mem
  obtain ⟨u,hu,eu⟩ := (hs _).mp hz
  obtain ⟨v,hv,evv⟩ := (hs _).mp hit
  exact ⟨sub v u,shape.2.1 v hv u hu,by rw [ev_sub]; linarith⟩

abbrev palette (d n : Int) (i j : Nat) :=
  Matrix.legal (width d n) (points d n) (rep.map (proj d n)) (lone.map (proj d n)) i j

theorem available (h : Same x y d n) (hs : Cover S x y m) (inj : Faithful x y)
    (p : Site x y m d n a i) (q : Site x y m d n b j)
    {t : ℝ} (nz : t ≠ 0) (mem : ∃ z ∈ S, z+t ∈ S)
    (rich : 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card)
    (anchors : (i≠0 ∧ j≠0) ∨ t≠b-a) :
    (∃ u ∈ dd, proj d n u ∈ palette d n i j ∧ ev x y u=t) ∧ (i≠0 ∨ j≠0) := by
  obtain ⟨u,hu,rfl⟩ := label hs mem
  have le := occurrence hs inj hu
  have split : u ∈ rep ∨ u ∈ lone := by
    rcases List.mem_cons.mp hu with he|he
    · exact (nz (by rw [he]; simp [ev])).elim
    exact List.mem_append.mp he
  rcases split with hr|hk
  · rw [shape.2.2.2.1 u hr] at le
    have entry := Matrix.legal_rep (k := lone.map (proj d n)) (s := points d n)
      p.1 q.1 (List.mem_map.mpr ⟨u,hr,rfl⟩ : proj d n u ∈ rep.map (proj d n))
    by_cases eq : ev x y u = b-a
    · obtain ⟨hi,hj⟩ := anchors.resolve_right (fun e => e eq)
      exact ⟨⟨u,hu,entry (.inr (.inr (edge h p q hi hj hr eq))),rfl⟩,.inl hi⟩
    rcases (Pairs.contacts rich (by omega)).1 eq with ha|hb
    · obtain ⟨l,hi⟩ := left_contact h hs p hu ha
      exact ⟨⟨u,hu,entry (.inl l),rfl⟩,.inl hi⟩
    · obtain ⟨r,hj⟩ := right_contact h hs q hu hb
      exact ⟨⟨u,hu,entry (.inr (.inl r)),rfl⟩,.inr hj⟩
  rw [shape.2.2.2.2.1 u hk] at le
  obtain ⟨_,ha,hb⟩ := (Pairs.contacts rich (by omega)).2 (by omega)
  obtain ⟨l,hi⟩ := left_contact h hs p hu ha
  obtain ⟨r,_⟩ := right_contact h hs q hu hb
  exact ⟨⟨u,hu,Matrix.legal_lone p.1 q.1 (List.mem_map.mpr ⟨u,hk,rfl⟩) l r,rfl⟩,.inl hi⟩

end Second.P61
end

-- SecondTierProjective
section
namespace Second.Matrix
open Finset
open scoped Classical

theorem difference {s t u v K L : ℝ} (hs : s*(u+L)=K*u) (ht : t*(v+L)=K*v) :
    (s-t)*(u+L)*(v+L) = K*L*(u-v) := by
  calc
    _ = s*(u+L)*(v+L) - t*(v+L)*(u+L) := by ring
    _ = _ := by rw [hs,ht]; ring

theorem quadrangle {x y z t a b c d x' y' z' t' M : ℝ}
    (hx : x' ≠ 0) (hy : y' ≠ 0) (hz : z' ≠ 0) (ht : t' ≠ 0)
    (h20 : (z-x)*z'*x'=M*(c-a)) (h31 : (t-y)*t'*y'=M*(d-b))
    (h21 : (z-y)*z'*y'=M*(c-b)) (h30 : (t-x)*t'*x'=M*(d-a)) :
    (z-x)*(t-y)*(c-b)*(d-a) = (z-y)*(t-x)*(c-a)*(d-b) := by
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) ht)
  calc
    _ = ((z-x)*z'*x')*((t-y)*t'*y')*(c-b)*(d-a) := by ring
    _ = ((z-y)*z'*y')*((t-x)*t'*x')*(c-a)*(d-b) := by rw [h20,h31,h21,h30]; ring
    _ = _ := by ring

structure Carries (S : Finset ℝ) (f : ℝ → ℝ) (x d m offset : ℝ) (u v : Int) (s : ℝ) : Prop where
  mem : s ∈ S
  source : d*(s-m) = x*((u:ℝ)-offset)
  target : d*f s = x*(v:ℝ)

variable {S : Finset ℝ} {f : ℝ → ℝ} {x d m offset K L : ℝ}

theorem scaled {u v u' v' : Int} {s s' : ℝ} (hx : x ≠ 0)
    (h : Carries S f x d m offset u v s) (h' : Carries S f x d m offset u' v' s')
    (law : ∀ z ∈ S, z*(f z+L)=K*f z) :
    ((u:ℝ)-u')*(f s+L)*(f s'+L)=K*L*((v:ℝ)-v') := by
  apply mul_left_cancel₀ hx
  have hs : x*((u:ℝ)-u') = d*(s-s') := by linarith [h.source,h'.source]
  have ht : x*((v:ℝ)-v') = d*(f s-f s') := by linarith [h.target,h'.target]
  calc
    _ = x*((u:ℝ)-u')*(f s+L)*(f s'+L) := by ring
    _ = d*((s-s')*(f s+L)*(f s'+L)) := by rw [hs]; ring
    _ = K*L*(x*((v:ℝ)-v')) := by
      rw [difference (law s h.mem) (law s' h'.mem),ht]
      ring
    _ = _ := by ring

theorem different {u v u' v' : Int} {s s' : ℝ} (hx : x ≠ 0) (hd : d ≠ 0)
    (inj : Set.InjOn f ↑S)
    (h : Carries S f x d m offset u v s) (h' : Carries S f x d m offset u' v' s')
    (ne : u ≠ u') : v ≠ v' := by
  intro eq
  have same : f s = f s' := mul_left_cancel₀ hd (by rw [h.target,h'.target,eq])
  have ss := inj h.mem h'.mem same
  have eu : (u:ℝ)-offset = (u':ℝ)-offset := mul_left_cancel₀ hx
    (by rw [← h.source,← h'.source,ss])
  apply ne
  exact_mod_cast (sub_left_inj.mp eu)

set_option maxHeartbeats 1000000 in
theorem no_lost {w : Nat} {r k pts : List Int} {e : Quad} (hx : x ≠ 0) (hd : d ≠ 0)
    (inj : Set.InjOn f ↑S) (law : ∀ z ∈ S, z*(f z+L)=K*f z)
    (pole : ∀ z ∈ S, f z ≠ -L)
    (mapped : ∀ u ∈ pts, ∃ v ∈ legal w pts r k e.a e.b,
        ∃ s, Carries S f x d m offset u v s)
    (fail : lost w pts r k e = true) : False := by
  obtain ⟨_,_,h0,h1,h2,h3,dist,block⟩ := lost_spec fail
  obtain ⟨v0,hv0,s0,p0⟩ := mapped _ h0
  obtain ⟨v1,hv1,s1,p1⟩ := mapped _ h1
  obtain ⟨v2,hv2,s2,p2⟩ := mapped _ h2
  obtain ⟨v3,hv3,s3,p3⟩ := mapped _ h3
  refine block v0 hv0 v1 hv1 v2 hv2 v3 hv3 ?_ ?_
  · simp only [distinct,Bool.and_eq_true,bne_iff_ne] at dist ⊢
    obtain ⟨⟨⟨⟨⟨n01,n02⟩,n03⟩,n12⟩,n13⟩,n23⟩ := dist
    exact ⟨⟨⟨⟨⟨different hx hd inj p0 p1 n01,different hx hd inj p0 p2 n02⟩,
      different hx hd inj p0 p3 n03⟩,different hx hd inj p1 p2 n12⟩,
      different hx hd inj p1 p3 n13⟩,different hx hd inj p2 p3 n23⟩
  · have reg (s : ℝ) (mem : s ∈ S) : f s+L ≠ 0 := fun hz =>
      pole s mem (eq_neg_of_add_eq_zero_left hz)
    have cr := quadrangle (reg s0 p0.mem) (reg s1 p1.mem) (reg s2 p2.mem) (reg s3 p3.mem)
      (scaled hx p2 p0 law) (scaled hx p3 p1 law) (scaled hx p2 p1 law) (scaled hx p3 p0 law)
    unfold ratio
    exact_mod_cast cr

end Second.Matrix
end

-- SecondTierP61Sound
section
namespace Second.P61
open Finset
open scoped Classical

theorem balanced {C : Finset ℝ} (sym : ∀ t ∈ C, -t ∈ C) : C.sum id = 0 := by
  have inj : Set.InjOn (fun t : ℝ => -t) ↑C := fun _ _ _ _ e => neg_injective e
  have eq : C.image (fun t => -t) = C :=
    eq_of_subset_of_card_le (image_subset_iff.mpr sym) (by rw [card_image_iff.mpr inj])
  have sm : C.sum id = -C.sum id := by
    conv => lhs; rw [← eq,sum_image inj]
    exact Finset.sum_neg_distrib (fun x : ℝ => x)
  linarith

theorem anchors {S C : Finset ℝ} {a b x y m L : ℝ} {d n : Int} {i j : Nat}
    (h : Same x y d n) (hs : Cover S x y m) (inj : Faithful x y)
    (p : Site x y m d n a i) (q : Site x y m d n b j)
    (nc : C.card = 6) (nz : 0 ∉ C) (inside : ∀ t ∈ C, ∃ z ∈ S, z+t ∈ S)
    (bal : b-a = L+C.sum id)
    (target : ∀ t ∈ C, t ≠ -L ∧ 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card) :
    (i ≠ 0 ∧ j ≠ 0) ∨ (∀ t ∈ C, t ≠ b-a) := by
  by_cases one : ∃ v ∈ lone, ev x y v ∈ C
  · obtain ⟨v,hv,mem⟩ := one
    have vd : v ∈ dd := List.mem_cons_of_mem _ (List.mem_append.mpr (.inr hv))
    have le := occurrence hs inj vd
    rw [shape.2.2.2.2.1 v hv] at le
    have hit := ((Pairs.contacts (target _ mem).2 (by omega)).2 (by omega)).2
    exact .inl ⟨(left_contact h hs p vd hit.1).2,(right_contact h hs q vd hit.2).2⟩
  have subC : C ⊆ rep.toFinset.image (ev x y) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := label hs (inside t ht)
    rcases List.mem_cons.mp hv with eq|mem
    · exact (nz (by simpa only [eq,ev,Int.cast_zero,zero_mul,add_zero] using ht)).elim
    rcases List.mem_append.mp mem with mem|mem
    · exact mem_image.mpr ⟨v,List.mem_toFinset.mpr mem,rfl⟩
    exact (one ⟨v,mem,ht⟩).elim
  have eq : C = rep.toFinset.image (ev x y) := by
    apply eq_of_subset_of_card_le subC
    rw [nc]
    exact card_image_le.trans (rep.toFinset_card_le.trans (by decide))
  have sym (t : ℝ) (ht : t ∈ C) : -t ∈ C := by
    rw [eq] at ht ⊢
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨(-v.1,-v.2), List.mem_toFinset.mpr
      (shape.2.2.2.2.2.1 v (List.mem_toFinset.mp hv)),by simp only [ev,Int.cast_neg]; ring⟩
  rw [balanced sym,add_zero] at bal
  right
  intro t ht hit
  exact (target _ (sym t ht)).1 (by rw [hit,bal])

theorem reverse_rich {A : Finset ℝ} {t : ℝ}
    (h : 3 ≤ (A.filter fun z => z+t ∈ A).card) :
    3 ≤ (A.filter fun z => z+(-t) ∈ A).card := by
  let B := A.filter fun z => z+t ∈ A
  have inj : Set.InjOn (fun z => z+t) ↑B := fun _ _ _ _ e => add_right_cancel e
  have subB : B.image (fun z => z+t) ⊆ A.filter (fun z => z+(-t) ∈ A) := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨mem,hit⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hit,by simpa using mem⟩
  have le := card_le_card subB
  rw [card_image_iff.mpr inj] at le
  exact h.trans le


theorem lifted_mapping {S C : Finset ℝ} {x y m : ℝ} {d n : Int} {f : ℝ → ℝ} {i j : Nat}
    (hs : Cover S x y m) (im : S.image f = C) (rat : (d:ℝ)*y=(n:ℝ)*x)
    (inC : ∀ t ∈ C, ∃ u ∈ dd, proj d n u ∈ palette d n i j ∧ ev x y u=t) :
    ∀ k ∈ points d n, ∃ l ∈ palette d n i j, ∃ s,
      Matrix.Carries S f x (d:ℝ) m ((3*(radius d n:Int)+1:Int):ℝ) k l s := by
  have use (v : V) : (d:ℝ)*ev x y v = x*(proj d n v : ℝ) := by
    unfold ev proj
    push_cast
    calc
      _ = (d:ℝ)*(v.1*x)+v.2*((d:ℝ)*y) := by ring
      _ = _ := by rw [rat]; ring
  intro k hk
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hk
  have sv := (hs _).mpr ⟨v,hv,rfl⟩
  have fv : f (m+ev x y v) ∈ C := by rw [← im]; exact mem_image_of_mem f sv
  obtain ⟨t,_,ht,eq⟩ := inC _ fv
  refine ⟨proj d n t,ht,m+ev x y v,sv,?_,by rw [← eq,use]⟩
  rw [add_sub_cancel_left,use]
  unfold position
  push_cast
  ring

set_option maxHeartbeats 1000000 in
theorem sound (book : ∀ d ∈ dens, ∀ n ∈ nums, test d n = true) :
    Refuted (Charts.plane[61]?.getD []) := by
  intro S C _ns nc nz inside L K ln _kn f _im _fi _law a b ha hb bal _A _B _wide _perm target _loc r
  obtain ⟨x,y,m,hx,hs,inj⟩ := convert r
  obtain ⟨d,hd,n,hn,h,hd0,ratio⟩ := pick hx
  obtain ⟨i,p⟩ := site_exists h hs ha
  obtain ⟨j,q⟩ := site_exists h hs hb
  have nd : (dd.map (proj d n)).Nodup := List.Nodup.map_on (proj_faithful h inj) shape.1
  have pass := book d hd n hn
  unfold test at pass
  rw [decide_eq_true nd,Bool.not_true,Bool.false_or] at pass
  have bounds := Matrix.or_exception p.1 q.1 (fun z hz =>
      ⟨(points_bounds d n z hz).1.le,(points_bounds d n z hz).2⟩) p.2.1 q.2.1 pass
  have alt := anchors h hs inj p q nc nz inside bal (fun t ht => ⟨(target t ht).1,(target t ht).2.1⟩)
  let good := dd.toFinset.filter fun u => proj d n u ∈ palette d n i j
  have bound : (good.image (ev x y)).card ≤ (palette d n i j).length := by
    have fi : Set.InjOn (proj d n) ↑good := by
      intro u hu v hv eq
      exact proj_faithful h inj u (List.mem_toFinset.mp (mem_filter.mp hu).1)
        v (List.mem_toFinset.mp (mem_filter.mp hv).1) eq
    have subg : good.image (proj d n) ⊆ (palette d n i j).toFinset := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact List.mem_toFinset.mpr (mem_filter.mp hv).2
    have count := card_le_card subg
    rw [card_image_iff.mpr fi] at count
    exact card_image_le.trans (count.trans (palette d n i j).toFinset_card_le)
  have includeC (t : ℝ) (ht : t ∈ C) : t ∈ good.image (ev x y) ∧ (i≠0 ∨ j≠0) := by
    obtain ⟨⟨u,hu,legal,eq⟩,some⟩ := available h hs inj p q
      (fun e => nz (e ▸ ht)) (inside t ht) (target t ht).2.1 (alt.imp_right (fun z => z t ht))
    exact ⟨mem_image.mpr ⟨u,mem_filter.mpr ⟨List.mem_toFinset.mpr hu,legal⟩,eq⟩,some⟩
  rcases bounds with bounds | ⟨e,he,ei,ej,bad⟩
  case inr =>
    have rat := ratio.resolve_right (fun empty => by rw [empty] at he; exact List.not_mem_nil he)
    have liftC : ∀ t ∈ C, ∃ u ∈ dd, proj d n u ∈ palette d n e.a e.b ∧ ev x y u=t := by
      intro t ht
      rw [ei,ej]
      obtain ⟨u,hu,eu⟩ := mem_image.mp (includeC t ht).1
      exact ⟨u,List.mem_toFinset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,eu⟩
    exact Matrix.no_lost hx (by exact_mod_cast hd0) _fi _law
      (fun z hz => (target (f z) (by rw [← _im]; exact mem_image_of_mem f hz)).1)
      (lifted_mapping hs _im rat liftC) bad
  change (palette d n i j).length ≤ 6 ∧ (6 ≤ (palette d n i j).length → i=j) at bounds
  have eqC : C = good.image (ev x y) :=
    eq_of_subset_of_card_le (fun t ht => (includeC t ht).1) (by rw [nc]; exact bound.trans bounds.1)
  have eqij := bounds.2 (by rw [← eqC,nc] at bound; exact bound)
  subst j
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < C.card by omega)
  have eqab := site_eq h p q ((includeC t ht).2.elim id id)
  subst b
  have sym (z : ℝ) (hz : z ∈ C) : -z ∈ C := by
    have ne : z≠0 := fun e => nz (e ▸ hz)
    have mem : ∃ u ∈ S, u+(-z) ∈ S := by
      obtain ⟨u,hu,hit⟩ := inside z hz
      exact ⟨u+z,hit,by simpa using hu⟩
    obtain ⟨v,hv,legal,eq⟩ := (available h hs inj p q
      (neg_ne_zero.mpr ne) mem (reverse_rich (target z hz).2.1) (.inr (by simpa using ne))).1
    rw [eqC]
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨List.mem_toFinset.mpr hv,legal⟩,eq⟩
  rw [balanced sym] at bal
  exact ln (by linarith)

end Second.P61
end

-- SecondTierP61Row01Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row1part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), test 1 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row02Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row2part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), test 2 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row03Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row3part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), test 3 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row04Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row4part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), test 4 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row05Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row5part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Int), test 5 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row05Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row5part1 : ∀ n ∈ ([14, 15] : List Int), test 5 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row06Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row6part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), test 6 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row07Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row7part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List Int), test 7 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row07Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row7part1 : ∀ n ∈ ([11, 12, 13, 14, 15] : List Int), test 7 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row08Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row8part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int), test 8 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row08Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row8part1 : ∀ n ∈ ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), test 8 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row09Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row9part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5] : List Int), test 9 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row09Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row9part1 : ∀ n ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), test 9 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row10Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row10part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8] : List Int), test 10 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row10Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row10part1 : ∀ n ∈ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List Int), test 10 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row10Part2
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row10part2 : ∀ n ∈ ([14, 15] : List Int), test 10 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row11Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row11part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9] : List Int), test 11 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row11Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row11part1 : ∀ n ∈ ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int), test 11 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row11Part2
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row11part2 : ∀ n ∈ ([8, 9, 10, 11, 12, 13] : List Int), test 11 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row11Part3
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row11part3 : ∀ n ∈ ([14, 15] : List Int), test 11 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row12Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row12part0 : ∀ n ∈ ([-14, -13, -12, -11, -10] : List Int), test 12 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row12Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row12part1 : ∀ n ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List Int), test 12 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row12Part2
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row12part2 : ∀ n ∈ ([11, 12, 13, 14, 15] : List Int), test 12 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row13Part0
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row13part0 : ∀ n ∈ ([-14, -13, -12, -11, -10] : List Int), test 13 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row13Part1
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row13part1 : ∀ n ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1] : List Int), test 13 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row13Part2
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row13part2 : ∀ n ∈ ([2, 3, 4, 5, 6, 7, 8, 9] : List Int), test 13 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Row13Part3
section
namespace Second.P61

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem row13part3 : ∀ n ∈ ([10, 11, 12, 13, 14, 15] : List Int), test 13 n = true := by decide +kernel

end Second.P61
end

-- SecondTierP61Result
section
namespace Second.P61

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem all_rows : ∀ d ∈ dens, ∀ n ∈ nums, test d n = true := by
  intro d hd
  simp only [dens,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1part0
  · exact row2part0
  · exact row3part0
  · exact row4part0
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ [14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact row5part0 n mem
    · exact row5part1 n mem
  · exact row6part0
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ [11, 12, 13, 14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact row7part0 n mem
    · exact row7part1 n mem
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact row8part0 n mem
    · exact row8part1 n mem
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5] ++ [-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact row9part0 n mem
    · exact row9part1 n mem
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8] ++ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ ([14, 15]))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem
    · exact row10part0 n mem
    · exact row10part1 n mem
    · exact row10part2 n mem
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9] ++ ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] ++ ([8, 9, 10, 11, 12, 13] ++ ([14, 15])))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem
    · exact row11part0 n mem
    · exact row11part1 n mem
    · exact row11part2 n mem
    · exact row11part3 n mem
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10] ++ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ++ ([11, 12, 13, 14, 15]))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem
    · exact row12part0 n mem
    · exact row12part1 n mem
    · exact row12part2 n mem
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10] ++ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1] ++ ([2, 3, 4, 5, 6, 7, 8, 9] ++ ([10, 11, 12, 13, 14, 15])))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem
    · exact row13part0 n mem
    · exact row13part1 n mem
    · exact row13part2 n mem
    · exact row13part3 n mem
  · exact row14

theorem closed : Refuted (Charts.plane[61]?.getD []) := sound all_rows

end Second.P61
end

-- SecondTierP61Leaf
section
namespace Second.P61
open Charts

theorem smaller (p58 : Refuted (plane[58]?.getD [])) (p60 : Refuted (plane[60]?.getD []))
    (p63 : Refuted (plane[63]?.getD [])) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 :=
  P59.smaller p58 p60 closed p63

end Second.P61
end

-- SecondTierAP
section
namespace Second.AP

abbrev V := Int × Int

def add (u v : V) : V := (u.1+v.1, u.2+v.2)
def sub (u v : V) : V := (u.1-v.1, u.2-v.2)
def neg (u : V) : V := (-u.1,-u.2)

structure P where
  a : Int
  b : Int
  c : Int

structure Q where
  d : Int
  e : Int
  f : Int
  g : Int

def mul (u v : V) : P := ⟨u.1*v.1, u.1*v.2+u.2*v.1, u.2*v.2⟩
def mul3 (u v w : V) : Q :=
  let p := mul u v
  ⟨p.a*w.1,p.a*w.2+p.b*w.1,p.b*w.2+p.c*w.1,p.c*w.2⟩

def mean (a b c l : V) : P :=
  let u := add a l
  let v := add b l
  let w := add c l
  let p := mul u w
  let q := mul v (add u w)
  ⟨2*p.a-q.a,2*p.b-q.b,2*p.c-q.c⟩

def pole (x y t a b z l : V) : Q :=
  let p := mul3 (sub x y) (sub z a) (add b l)
  let q := mul3 (sub x t) (sub b a) (add z l)
  ⟨p.d-q.d,p.e-q.e,p.f-q.f,p.g-q.g⟩

def narrow (bx by' : Nat) (u v : Int) : Bool :=
  let g : Int := Nat.gcd u.natAbs v.natAbs
  let a := u / g
  let b := v / g
  g != 0 && a*g == u && b*g == v && (a != 0 || b != 0) &&
    a.natAbs ≤ bx && b.natAbs ≤ by'

def split (bx by' : Nat) (p : P) : Bool :=
  (List.range 65).any fun k =>
    let s := Int.ofNat k
    s*s == p.b*p.b-4*p.a*p.c &&
      narrow bx by' (p.b+s) (2*p.c) && narrow bx by' (p.b-s) (2*p.c)

def cut (bx by' : Nat) (p : P) (q : Q) : Bool :=
  if p.c == 0 then
    q.d*p.b^3 - q.e*p.a*p.b^2 + q.f*p.a^2*p.b - q.g*p.a^3 != 0 ||
      narrow bx by' p.a p.b
  else
    let h := p.c*q.f-q.g*p.b
    let u := p.c^2*q.d-p.a*h
    let v := p.c*(p.c*q.e-q.g*p.a)-p.b*h
    p.a*v^2-p.b*u*v+p.c*u^2 != 0 || narrow bx by' u v || split bx by' p

def rejects (bx by' : Nat) (sites : List V) (x y l : V) (labels : List V) : Bool :=
  l == (0,0) || labels.contains (neg l) ||
    labels.all fun a => labels.all fun b => a == b || labels.all fun c =>
      c == a || c == b || sites.any fun t => labels.all fun z =>
        z == a || z == b || z == c || cut bx by' (mean a b c l) (pole x y t a b z l)

end Second.AP
end

-- SecondTierAxes
section
namespace Second.Matrix

def axisCheck (w : Nat) (s r k : List Int) (es : List Quad) : Bool :=
  let ms := r.map (repMask w s) ++ k.map (loneMask w s)
  let z := tally w ms
  let deny := vertical w s 0 ||| horizontal w s 0
  let mask := deny ||| cover w es
  let diag := mask ||| diagonal w 0
  let axes := spread w w ||| spread 1 w
  (z.getD 5 0 ||| diag == diag) && (z.getD 6 0 ||| mask == mask) &&
    ((z.getD 4 0 &&& axes) ||| deny == deny)

variable {es : List Quad} {w a b : Nat} {s r k : List Int}

theorem axis_free (ha : a < w) (hb : b < w)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < (w:Int)) (na : (a:Int) ∉ s) (nb : (b:Int) ∉ s)
    (hc : axisCheck w s r k es = true) (many : 5 ≤ (legal w s r k a b).length) :
    a ≠ 0 ∧ b ≠ 0 := by
  let ms := r.map (repMask w s) ++ k.map (loneMask w s)
  let deny := vertical w s 0 ||| horizontal w s 0
  let axes := spread w w ||| spread 1 w
  have idx : w*b+a < w*w := by
    have h := Nat.mul_le_mul_left w (show b+1 ≤ w from hb)
    rw [Nat.mul_succ] at h
    omega
  have len : (legal w s r k a b).length =
      (ms.filter fun m => m.testBit (w*b+a)).length := by
    simp only [legal,ms,List.filter_append,List.filter_map,List.length_append,List.length_map,Function.comp_def]
  rw [len] at many
  have h := tally_hit idx ms 4 (by decide) many
  have eq : ((tally w ms).getD 4 0 &&& axes) ||| deny = deny :=
    eq_of_beq (Bool.and_eq_true_iff.mp hc).2
  have off : ¬axes.testBit (w*b+a) = true := by
    intro on
    have hit : deny.testBit (w*b+a) = true := by
      rw [← eq, Nat.testBit_or, Nat.testBit_and,h,on,Bool.true_and,Bool.true_or]
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with h|h
    · exact na (vertical_zero ha hs h)
    exact nb (horizontal_zero ha hs h)
  unfold axes at off
  rw [Nat.testBit_or,Bool.or_eq_true] at off
  constructor
  · intro eq
    exact off (.inl ((spread_iff ..).mpr ⟨b,hb,by rw [eq,Nat.add_zero]⟩))
  · intro eq
    exact off (.inr ((spread_iff ..).mpr ⟨a,ha,by rw [eq,Nat.mul_zero,Nat.zero_add,Nat.one_mul]⟩))

theorem axis_or_exception {es : List Quad} {w a b : Nat} {s r k : List Int} (ha : a < w) (hb : b < w)
    (hs : ∀ x ∈ s, 0 ≤ x ∧ x < (w:Int)) (na : (a:Int) ∉ s) (nb : (b:Int) ∉ s)
    (hes : ∀ e ∈ es, e.a < w)
    (hc : axisCheck w s r k es = true) :
    ((legal w s r k a b).length ≤ 6 ∧ (6 ≤ (legal w s r k a b).length → a=b)) ∨
      (∃ e ∈ es, e.a=a ∧ e.b=b) := by
  let ms := r.map (repMask w s) ++ k.map (loneMask w s)
  let deny := vertical w s 0 ||| horizontal w s 0 ||| cover w es
  unfold axisCheck at hc
  obtain ⟨hc,_⟩ := Bool.and_eq_true_iff.mp hc
  by_cases hit : (cover w es).testBit (w*b+a) = true
  · obtain ⟨e,he,eq⟩ := cover_mem hit
    have good := hes e he
    have same := coord ha good eq
    exact .inr ⟨e,he,same.1.symm,same.2.symm⟩
  left
  have idx : w*b+a < w*w := by
    have h := Nat.mul_le_mul_left w (show b+1 ≤ w from hb)
    rw [Nat.mul_succ] at h
    omega
  have len : (legal w s r k a b).length =
      (ms.filter fun m => m.testBit (w*b+a)).length := by
    simp only [legal,ms,List.filter_append,List.filter_map,List.length_append,List.length_map,Function.comp_def]
  have clear : ¬deny.testBit (w*b+a) = true := by
    unfold deny
    rw [Nat.testBit_or,Bool.or_eq_true,or_iff_left hit,Nat.testBit_or,Bool.or_eq_true]
    rintro (h|h)
    · exact na (vertical_zero ha hs h)
    · exact nb (horizontal_zero ha hs h)
  change ((((tally w ms).getD 5 0 ||| (deny ||| diagonal w 0)) == (deny ||| diagonal w 0)) &&
    (((tally w ms).getD 6 0 ||| deny) == deny)) = true at hc
  obtain ⟨h₆,h₇⟩ := Bool.and_eq_true_iff.mp hc
  rw [len]
  constructor
  · apply Nat.le_of_not_gt
    intro count
    have h := tally_hit idx ms 6 (by decide) count
    apply clear
    have eq := congrArg (fun x : Nat => x.testBit (w*b+a)) (eq_of_beq h₇)
    rw [← eq, Nat.testBit_or,h,Bool.true_or]
  · intro count
    have h := tally_hit idx ms 5 (by decide) count
    have eq := congrArg (fun x : Nat => x.testBit (w*b+a)) (eq_of_beq h₆)
    have hit : (deny ||| diagonal w 0).testBit (w*b+a) = true :=
      by rw [← eq, Nat.testBit_or,h,Bool.true_or]
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact diagonal_zero ha (hit.resolve_left clear)

end Second.Matrix
end

-- SecondTierPanel
section
namespace Second.AP

structure Panel where
  pts : List V
  rep : List V
  lone : List V
  u : V
  v : V
  w : V
  rest : List V

namespace Panel

def dd (p : Panel) := (0,0) :: (p.rep ++ p.lone)
def pairs (p : Panel) (t : V) := p.pts.filter fun u => p.pts.any fun v => sub v u == t

def ext (t : V) : Prop := -7 ≤ t.1 ∧ t.1 ≤ 5 ∧ -2 ≤ t.2 ∧ t.2 ≤ 4
def small (t : V) : Prop := -14 ≤ t.1 ∧ t.1 ≤ 14 ∧ -8 ≤ t.2 ∧ t.2 ≤ 8
instance (t : V) : Decidable (ext t) := by unfold ext; infer_instance
instance (t : V) : Decidable (small t) := by unfold small; infer_instance

def table (p : Panel) : Prop :=
  p.dd.Nodup ∧
  (∀ a ∈ p.pts, ∀ b ∈ p.pts, sub a b ∈ p.dd) ∧
  (∀ t ∈ p.dd, ∃ a ∈ p.pts, ∃ b ∈ p.pts, sub a b = t) ∧
  (∀ t ∈ p.rep, (p.pairs t).length = 2) ∧
  (∀ t ∈ p.lone, (p.pairs t).length = 1) ∧
  (1,0) ∈ p.dd ∧
  (∀ a ∈ p.pts, ∀ t ∈ p.dd, ext (sub a t)) ∧
  (∀ a ∈ p.pts, ext a) ∧
  (∀ t ∈ p.dd, -4 ≤ t.1 ∧ t.1 ≤ 4 ∧ -2 ≤ t.2 ∧ t.2 ≤ 2) ∧
  (∀ t ∈ p.rep, -2 ≤ t.1 ∧ t.1 ≤ 2 ∧ -2 ≤ t.2 ∧ t.2 ≤ 2) ∧
  p.u ∈ p.pts ∧ p.v ∈ p.pts ∧ p.w ∈ p.pts ∧ p.u ≠ p.v ∧ p.u ≠ p.w ∧ p.v ≠ p.w ∧
  sub p.u p.v = sub p.v p.w ∧
  (∀ t ∈ p.rest, t ∈ p.pts ∧ t ≠ p.u ∧ t ≠ p.v ∧ t ≠ p.w)

def proj (d n : Int) (v : V) := v.1*d+v.2*n
def radius (d n : Int) := 6*d.natAbs+3*n.natAbs
def width (d n : Int) := 2*radius d n+3
def position (d n : Int) (v : V) := proj d n v + d - n + (radius d n : Int)+1
def points (p : Panel) (d n : Int) := p.pts.map (position d n)

def palette (p : Panel) (d n : Int) (i j : Nat) :=
  Matrix.legal (width d n) (p.points d n) (p.rep.map (proj d n)) (p.lone.map (proj d n)) i j

def representative (d n : Int) : Bool := d == 1 && n == 15

def no_zero (d n : Int) (v : V) : Bool :=
  (!representative d n || decide (small v)) && proj d n v != 0

def yes_zero (d n : Int) (v : V) : Bool :=
  (!representative d n || decide (small v)) && proj d n v == 0

def mismatch (d n : Int) (u v t a b c z l : V) : Bool :=
  if representative d n then cut 14 8 (mean a b c l) (pole u v t a b z l)
  else
    let g := proj d n
    2*g (add a l)*g (add c l) != g (add b l)*(g (add a l)+g (add c l)) ||
      (g u-g v)*(g z-g a)*g (add b l) != (g u-g t)*(g b-g a)*g (add z l)

def indivisible (d n : Int) (a b l : V) : Bool :=
  let i := proj d n (add a l)
  let j := proj d n (add b l)
  !representative d n && (i*j)%(2*i-j) != 0

def failed (p : Panel) (d n : Int) (l : V) (f : List V) : Bool :=
  f.all fun a => f.all fun b => a == b || indivisible d n a b l || f.all fun c =>
    c == a || c == b || p.rest.any fun t => f.all fun z =>
      z == a || z == b || z == c || mismatch d n p.u p.v t a b c z l

def reaches (p : Panel) (d n : Int) (b l s : V) : Bool :=
  if representative d n then
    (b :: p.pts).any fun t => !no_zero d n (sub (sub t s) l)
  else ((b :: p.pts).map (proj d n)).contains (proj d n s+proj d n l)

def thin (p : Panel) (d n : Int) (a b l : V) : Bool :=
  ((a :: p.pts).filter (p.reaches d n b l)).length ≤ 1

def sumV : List V → V
  | [] => (0,0)
  | u :: us => add u (sumV us)

def blocked (p : Panel) (d n : Int) (a b : V) (f : List V) : Bool :=
  let l := sub (sub b a) (sumV f)
  yes_zero d n l || f.any (fun u => yes_zero d n (add u l)) ||
    p.thin d n a b l || p.failed d n l f

def arm (e : Matrix.Quad) : V := (e.s0,e.s1)
def tip (e : Matrix.Quad) : V := (e.s2,e.s3)

def direct (p : Panel) (d n : Int) (i j : Nat) (u : V) : Bool :=
  let t := proj d n u
  let left := (p.points d n).contains ((i:Int)+t)
  let right := (p.points d n).contains ((j:Int)-t)
  left && right || p.rep.contains u && (left || right || t == (j:Int)-i)

def options (p : Panel) (d n : Int) (e : Matrix.Quad) :=
  p.dd.filter (p.direct d n e.a e.b)

def choices : Nat → List V → List (List V)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x :: xs => choices (n+1) xs ++ (choices n xs).map (List.cons x)

def invalid (p : Panel) (d n : Int) (e : Matrix.Quad) : Bool :=
  decide (ext (arm e)) && decide (ext (tip e)) &&
    (e.a : Int) == position d n (arm e) && (e.b : Int) == position d n (tip e) &&
    (choices 6 (p.options d n e)).all (p.blocked d n (arm e) (tip e))

def test (p : Panel) (holes : Int → Int → List Matrix.Quad) (d n : Int) : Bool :=
  !(decide ((p.dd.map (proj d n)).Nodup)) ||
    (Matrix.axisCheck (width d n) (p.points d n) (p.rep.map (proj d n))
      (p.lone.map (proj d n)) (holes d n) && (holes d n).all (p.invalid d n))

end Panel
end Second.AP
end

-- SecondTierProjection
section
namespace Second.AP.Panel
open Finset
open scoped Classical

noncomputable def ev (x y : ℝ) (v : V) : ℝ := v.1*x+v.2*y
def Same (x y : ℝ) (d n : Int) : Prop :=
  ∀ v : V, small v → (ev x y v = 0 ↔ proj d n v = 0)

variable {x y m : ℝ} {d n : Int} {S : Finset ℝ}

theorem same_ratio (hx : x ≠ 0) (hd : d ≠ 0) (h : (d:ℝ)*y = (n:ℝ)*x) :
    ∀ v : V, ev x y v = 0 ↔ proj d n v = 0 := by
  intro v
  have eq : x*(proj d n v : ℝ) = (d:ℝ)*ev x y v := by
    unfold ev proj
    push_cast
    calc
      _ = (d:ℝ)*(v.1*x)+v.2*((n:ℝ)*x) := by ring
      _ = _ := by rw [← h]; ring
  constructor
  · intro z
    rw [z,mul_zero] at eq
    exact_mod_cast (mul_eq_zero.mp eq).resolve_left hx
  · intro z
    rw [z,Int.cast_zero,mul_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hd)


def Sample (x y : ℝ) (d n : Int) : Prop :=
  Same x y d n ∧ (representative d n = true →
    ∀ a b : Int, a.natAbs ≤ 14 → b.natAbs ≤ 8 → a ≠ 0 ∨ b ≠ 0 →
    (a:ℝ)*x+(b:ℝ)*y ≠ 0) ∧
    (representative d n = false → d ≠ 0 ∧ (d:ℝ)*y = (n:ℝ)*x)

theorem sample_exact (hx : x ≠ 0) (hd : d ≠ 0) (hn : n ≤ 14)
    (h : (d:ℝ)*y = (n:ℝ)*x) : Sample x y d n := by
  refine ⟨fun v _ => same_ratio hx hd h v,?_,fun _ => ⟨hd,h⟩⟩
  intro rep
  have eq : n = 15 := eq_of_beq (Bool.and_eq_true_iff.mp rep).2
  omega

def dens : List Int := [1,2,3,4,5,6,7,8]
def nums : List Int := [-14,-13,-12,-11,-10,-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

theorem den_mem (d : Int) (h : 1 ≤ d ∧ d ≤ 8) : d ∈ dens := by
  simp only [dens,List.mem_cons,List.not_mem_nil]
  omega

theorem num_mem (n : Int) (h : -14 ≤ n ∧ n ≤ 15) : n ∈ nums := by
  simp only [nums,List.mem_cons,List.not_mem_nil]
  omega

theorem pick (hx : x ≠ 0) : ∃ d ∈ dens, ∃ n ∈ nums, Sample x y d n := by
  by_cases hit : ∃ v : V, small v ∧ v.2 ≠ 0 ∧ ev x y v = 0
  · obtain ⟨v,hv,ne,eq⟩ := hit
    unfold ev at eq
    unfold small at hv
    by_cases pos : 0 < v.2
    · have e : (v.2:ℝ)*y = ((-v.1:Int):ℝ)*x := by rw [Int.cast_neg,neg_mul]; linarith
      exact ⟨v.2,den_mem _ (by omega),-v.1,num_mem _ (by omega),sample_exact hx ne (by omega) e⟩
    · have e : ((-v.2:Int):ℝ)*y = (v.1:ℝ)*x := by rw [Int.cast_neg,neg_mul]; linarith
      have dne : -v.2 ≠ 0 := by omega
      exact ⟨-v.2,den_mem _ (by omega),v.1,num_mem _ (by omega),sample_exact hx dne (by omega) e⟩

  refine ⟨1,den_mem _ (by decide),15,num_mem _ (by decide),?_,?_,?_⟩
  · intro v hv
    constructor
    · intro eq
      have z : v.2 = 0 := Classical.byContradiction fun ne => hit ⟨v,hv,ne,eq⟩
      unfold ev at eq
      rw [z,Int.cast_zero,zero_mul,add_zero] at eq
      have nz : v.1 = 0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right hx
      simp [proj,z,nz]
    · unfold small at hv
      unfold proj
      intro eq
      have z : v.2 = 0 := by omega
      have nz : v.1 = 0 := by omega
      simp [ev,z,nz]
  · intro _ a b ha hb nz eq
    have bz : b ≠ 0 := by
      intro z
      rw [z, Int.cast_zero,zero_mul,add_zero] at eq
      have az : a = 0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right hx
      exact nz.elim (fun h => h az) (fun h => h z)
    exact hit ⟨(a,b),by simp only [small]; omega,bz,eq⟩
  · intro bad; exact ((by decide : representative 1 15 ≠ false) bad).elim

theorem ev_sub (x y : ℝ) (u v : V) :
    ev x y (sub u v) = ev x y u - ev x y v := by
  unfold ev sub
  push_cast
  ring

theorem proj_sub (d n : Int) (u v : V) :
    proj d n (sub u v) = proj d n u - proj d n v := by
  simp only [proj,sub,Int.sub_mul]
  omega


theorem ev_add (x y : ℝ) (u v : V) :
    ev x y (add u v) = ev x y u + ev x y v := by
  unfold ev add
  push_cast
  ring

theorem small_sub {u v : V} (hu : ext u) (hv : ext v) : small (sub u v) := by
  unfold ext at hu hv
  simp only [small,sub]
  omega

theorem position_bounds (d n : Int) {u : V} (hu : ext u) :
    0 < position d n u ∧ position d n u < (width d n : Int) := by
  unfold ext at hu
  have bound₁ : ((u.1+1)*d).natAbs ≤ 6*d.natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have bound₂ : ((u.2-1)*n).natAbs ≤ 3*n.natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Int.add_mul,Int.one_mul] at bound₁
  rw [Int.sub_mul,Int.one_mul] at bound₂
  unfold position proj width radius
  omega

theorem position_eq (h : Same x y d n) {u v : V} (hu : ext u) (hv : ext v) :
    position d n u = position d n v ↔ ev x y u = ev x y v := by
  have e := h _ (small_sub hu hv)
  rw [ev_sub,proj_sub,sub_eq_zero,sub_eq_zero] at e
  unfold position
  rw [e]
  omega


def lift (u : V) : Rect.F := ⟨u.1,u.2,0,0,0⟩

variable {P : Panel} (shape : P.table)
include shape

theorem pts_ext {u : V} (hu : u ∈ P.pts) : ext u :=
  shape.2.2.2.2.2.2.2.1 u hu

theorem ext_sub {u t : V} (hu : u ∈ P.pts) (ht : t ∈ P.dd) : ext (sub u t) :=
  shape.2.2.2.2.2.2.1 u hu t ht

theorem points_bounds (d n : Int) :
    ∀ i ∈ P.points d n, 0 < i ∧ i < (width d n : Int) := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
  exact position_bounds _ _ (pts_ext shape hu)

theorem sv {u v : V} (hu : u ∈ P.dd) (hv : v ∈ P.dd) : small (sub u v) := by
  have bounds := shape.2.2.2.2.2.2.2.2.1
  have ub := bounds u hu
  have vb := bounds v hv
  simp only [small,sub]
  omega

theorem proj_faithful (h : Same x y d n)
    (inj : ∀ u ∈ P.dd, ∀ v ∈ P.dd, ev x y u = ev x y v → u=v) :
    ∀ u ∈ P.dd, ∀ v ∈ P.dd, proj d n u = proj d n v → u=v := by
  intro u hu v hv eq
  apply inj u hu v hv
  have e := h _ (sv shape hu hv)
  rw [ev_sub,proj_sub,sub_eq_zero,sub_eq_zero] at e
  exact e.mpr eq

theorem convert {S : Finset ℝ} (h : Charts.Realised S (P.pts.map lift)) :
    ∃ x y m : ℝ, x ≠ 0 ∧ (∀ z, z ∈ S ↔ ∃ u ∈ P.pts, m+ev x y u = z) ∧
      ∀ u ∈ P.dd, ∀ v ∈ P.dd, ev x y u = ev x y v → u=v := by
  obtain ⟨p,m,hs,inj⟩ := h
  have act (u : V) : Rect.atF p (lift u) = ev p.x p.y u := by simp [lift,Rect.atF,ev]
  have mem (u : V) (hu : u ∈ P.dd) : lift u ∈ Rect.dd (P.pts.map lift) (P.pts.map lift) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := shape.2.2.1 u hu
    exact List.mem_flatMap.mpr ⟨lift a,List.mem_map.mpr ⟨a,ha,rfl⟩,
      List.mem_map.mpr ⟨lift b,List.mem_map.mpr ⟨b,hb,rfl⟩,rfl⟩⟩
  have faithful (u : V) (hu : u ∈ P.dd) (v : V) (hv : v ∈ P.dd)
      (he : ev p.x p.y u = ev p.x p.y v) : u=v := by
    have eq := inj (lift u) (mem u hu) (lift v) (mem v hv) (by rw [act,act,he])
    exact congrArg (fun f : Rect.F => (f.x,f.y)) eq
  refine ⟨p.x,p.y,m,?_,?_,faithful⟩
  · intro zero
    have eq := faithful (1,0) shape.2.2.2.2.2.1 (0,0) List.mem_cons_self (by simp [ev,zero])
    exact (by decide : ((1,0):V) ≠ (0,0)) eq
  · intro z
    rw [hs]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact ⟨v,hv,by rw [act]⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨lift v,List.mem_map.mpr ⟨v,hv,rfl⟩,by rw [act]⟩

end Second.AP.Panel
end

-- SecondTierAPLinear
section
namespace Second.AP

def Generic (bx by' : Nat) (x y : ℝ) : Prop :=
  ∀ a b : Int, a.natAbs ≤ bx → b.natAbs ≤ by' → a ≠ 0 ∨ b ≠ 0 →
    (a:ℝ)*x+(b:ℝ)*y ≠ 0

noncomputable def ep (x y : ℝ) (p : P) : ℝ :=
  (p.a:ℝ)*x^2+(p.b:ℝ)*x*y+(p.c:ℝ)*y^2

noncomputable def eq3 (x y : ℝ) (q : Q) : ℝ :=
  (q.d:ℝ)*x^3+(q.e:ℝ)*x^2*y+(q.f:ℝ)*x*y^2+(q.g:ℝ)*y^3

variable {x y : ℝ} {bx by' : Nat} {p : P} {q : Q} {u v : Int}

theorem narrow_sound (gen : Generic bx by' x y) (ok : narrow bx by' u v = true) :
    (u:ℝ)*x+(v:ℝ)*y ≠ 0 := by
  let g : Int := Nat.gcd u.natAbs v.natAbs
  let a := u / g
  let b := v / g
  simp only [narrow,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  change (((((g ≠ 0 ∧ a*g = u) ∧ b*g = v) ∧ (a ≠ 0 ∨ b ≠ 0)) ∧
    a.natAbs ≤ bx) ∧ b.natAbs ≤ by') at ok
  obtain ⟨⟨⟨⟨⟨g0,ua⟩,vb⟩,nz⟩,ha⟩,hb⟩ := ok
  have nzg : (g:ℝ) ≠ 0 := by exact_mod_cast g0
  have he : (u:ℝ)*x+(v:ℝ)*y = (g:ℝ)*((a:ℝ)*x+(b:ℝ)*y) := by
    calc
      _ = ((a*g:Int):ℝ)*x+((b*g:Int):ℝ)*y := by rw [ua,vb]
      _ = _ := by push_cast; ring
  rw [he]
  exact mul_ne_zero nzg (gen a b ha hb nz)

theorem split_sound (gen : Generic bx by' x y) (ok : split bx by' p = true) :
    ep x y p ≠ 0 := by
  intro zero
  obtain ⟨k,_,test⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨disc,h₁⟩,h₂⟩ := test
  have ne := mul_ne_zero (narrow_sound gen h₁) (narrow_sound gen h₂)
  let t := Int.ofNat k
  have hd : (t:ℝ)*t = (p.b:ℝ)*p.b-4*p.a*p.c := by exact_mod_cast disc
  apply ne
  change (((p.b+t:Int):ℝ)*x+((2*p.c:Int):ℝ)*y)*
    (((p.b-t:Int):ℝ)*x+((2*p.c:Int):ℝ)*y) = 0
  push_cast
  calc
    _ = ((p.b:ℝ)*x+2*p.c*y)^2 - (t:ℝ)*t*x^2 := by ring
    _ = 4*(p.c:ℝ)*ep x y p := by rw [hd]; unfold ep; ring
    _ = 0 := by rw [zero,mul_zero]

theorem reduce_line (hx : x ≠ 0)
    (lin : (u:ℝ)*x+(v:ℝ)*y = 0) (zero : eq3 x y q = 0) :
    q.d*v^3-q.e*u*v^2+q.f*u^2*v-q.g*u^3 = 0 := by
  have vy : (v:ℝ)*y = -(u:ℝ)*x := by linarith
  have he : (q.d:ℝ)*v^3-q.e*u*v^2+q.f*u^2*v-q.g*u^3 = 0 := by
    apply (mul_eq_zero.mp (show
      ((q.d:ℝ)*v^3-q.e*u*v^2+q.f*u^2*v-q.g*u^3)*x^3 = 0 from ?_)).resolve_right
      (pow_ne_zero 3 hx)
    calc
      _ = q.d*v^3*x^3+q.e*v^2*x^2*(-(u:ℝ)*x)+q.f*v*x*(-(u:ℝ)*x)^2+q.g*(-(u:ℝ)*x)^3 := by ring
      _ = (v:ℝ)^3*eq3 x y q := by rw [← vy]; unfold eq3; ring
      _ = 0 := by rw [zero,mul_zero]
  exact_mod_cast he

theorem reduce_quad (hx : x ≠ 0)
    (lin : (u:ℝ)*x+(v:ℝ)*y = 0) (zero : ep x y p = 0) :
    p.a*v^2-p.b*u*v+p.c*u^2 = 0 := by
  have vy : (v:ℝ)*y = -(u:ℝ)*x := by linarith
  have he : (p.a:ℝ)*v^2-p.b*u*v+p.c*u^2 = 0 := by
    apply (mul_eq_zero.mp (show ((p.a:ℝ)*v^2-p.b*u*v+p.c*u^2)*x^2=0 from ?_)).resolve_right
      (pow_ne_zero 2 hx)
    calc
      _ = (p.a:ℝ)*v^2*x^2+p.b*v*x*(-(u:ℝ)*x)+p.c*(-(u:ℝ)*x)^2 := by ring
      _ = (v:ℝ)^2*ep x y p := by rw [← vy]; unfold ep; ring
      _ = 0 := by rw [zero,mul_zero]
  exact_mod_cast he

end Second.AP
end

-- SecondTierAPLogic
section
namespace Second.AP

variable {x y : ℝ} {bx by' : Nat} {p : P} {q : Q}

set_option maxHeartbeats 800000 in
theorem cut_sound (hx : x ≠ 0) (gen : Generic bx by' x y)
    (hp : ep x y p = 0) (hq : eq3 x y q = 0) (ok : cut bx by' p q = true) : False := by
  unfold cut at ok
  split at ok
  · rename_i hc
    have z : p.c = 0 := eq_of_beq hc
    have lin : (p.a:ℝ)*x+(p.b:ℝ)*y = 0 := by
      apply (mul_eq_zero.mp (show ((p.a:ℝ)*x+(p.b:ℝ)*y)*x = 0 from ?_)).resolve_right hx
      calc
        _ = ep x y p := by unfold ep; rw [z,Int.cast_zero]; ring
        _ = 0 := hp
    rcases Bool.or_eq_true_iff.mp ok with bad|small
    · exact (bne_iff_ne.mp bad) (reduce_line hx lin hq)
    exact narrow_sound gen small lin
  · let h := p.c*q.f-q.g*p.b
    let u := p.c^2*q.d-p.a*h
    let v := p.c*(p.c*q.e-q.g*p.a)-p.b*h
    have lin : (u:ℝ)*x+(v:ℝ)*y = 0 := by
      apply (mul_eq_zero.mp (show ((u:ℝ)*x+(v:ℝ)*y)*x^2 = 0 from ?_)).resolve_right
        (pow_ne_zero 2 hx)
      calc
        _ = (p.c:ℝ)^2*eq3 x y q - ((p.c:ℝ)*q.g*y+h*x)*ep x y p := by
          unfold eq3 ep u v h
          push_cast
          ring
        _ = 0 := by rw [hp,hq,mul_zero,mul_zero,sub_zero]
    simp only [Bool.or_eq_true,bne_iff_ne] at ok
    rcases ok with (bad|small)|factor
    · exact bad (reduce_quad hx lin hp)
    · exact narrow_sound gen small lin
    exact split_sound gen factor hp

end Second.AP
end

-- SecondTierAPEval
section
namespace Second.AP.Panel

variable {x y : ℝ} {d n : Int} {u v t a b c z l : V}

theorem sample_agrees (hx : x ≠ 0) (sm : Sample x y d n)
    (ok : (!representative d n || decide (small u)) = true) :
    ev x y u = 0 ↔ proj d n u = 0 := by
  rcases Bool.or_eq_true_iff.mp ok with rat|short
  · obtain ⟨hd,h⟩ := sm.2.2 (by simpa using rat)
    exact same_ratio hx hd h u
  exact sm.1 _ (of_decide_eq_true short)

theorem exclude_zero (hx : x ≠ 0) (sm : Sample x y d n) (ok : no_zero d n u = true) :
    ev x y u ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
  exact fun h => bne_iff_ne.mp h₂ ((sample_agrees hx sm h₁).mp h)

theorem force_zero (hx : x ≠ 0) (sm : Sample x y d n) (ok : yes_zero d n u = true) :
    ev x y u = 0 := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp ok
  exact (sample_agrees hx sm h₁).mpr (eq_of_beq h₂)

theorem scale (rat : (d:ℝ)*y=(n:ℝ)*x) (u : V) :
    (d:ℝ)*ev x y u = x*(proj d n u:ℝ) := by
  unfold ev proj
  push_cast
  calc
    _ = (d:ℝ)*(u.1*x)+u.2*((d:ℝ)*y) := by ring
    _ = _ := by rw [rat]; ring

theorem real_mean (x y : ℝ) (u v w : V) :
    ep x y (mul u w) = ev x y u * ev x y w ∧
    eq3 x y (mul3 u v w) = ev x y u * ev x y v * ev x y w := by
  constructor
  · unfold ep mul ev
    push_cast
    ring
  · simp only [eq3,mul3,mul,ev]
    push_cast
    ring

theorem eval_mean (x y : ℝ) (a b c l : V) :
    ep x y (mean a b c l) =
    2*ev x y (add a l)*ev x y (add c l) -
      ev x y (add b l)*(ev x y (add a l)+ev x y (add c l)) := by
  have he (p q : AP.P) :
      ep x y ⟨2*p.a-q.a,2*p.b-q.b,2*p.c-q.c⟩ = 2*ep x y p - ep x y q := by
    unfold ep
    push_cast
    ring
  calc
    _ = 2*ep x y (mul (add a l) (add c l)) -
        ep x y (mul (add b l) (add (add a l) (add c l))) :=
      he (mul (add a l) (add c l)) (mul (add b l) (add (add a l) (add c l)))
    _ = _ := by
      rw [(real_mean x y (add a l) a (add c l)).1,
        (real_mean x y (add b l) a (add (add a l) (add c l))).1,ev_add x y (add a l)]
      ring

theorem eval_pole (x y : ℝ) (u v t a b z l : V) :
    eq3 x y (pole u v t a b z l) =
    ev x y (sub u v)*ev x y (sub z a)*ev x y (add b l) -
      ev x y (sub u t)*ev x y (sub b a)*ev x y (add z l) := by
  have he (p q : AP.Q) :
      eq3 x y ⟨p.d-q.d,p.e-q.e,p.f-q.f,p.g-q.g⟩ = eq3 x y p - eq3 x y q := by
    unfold eq3
    push_cast
    ring
  calc
    _ = eq3 x y (mul3 (sub u v) (sub z a) (add b l)) -
        eq3 x y (mul3 (sub u t) (sub b a) (add z l)) :=
      he (mul3 (sub u v) (sub z a) (add b l)) (mul3 (sub u t) (sub b a) (add z l))
    _ = _ := by
      rw [(real_mean x y (sub u v) (sub z a) (add b l)).2,
        (real_mean x y (sub u t) (sub b a) (add z l)).2]

end Second.AP.Panel
end

-- SecondTierSample
section
namespace Second.AP.Panel

variable {x y : ℝ} {d n : Int} {u v t a b c z l : V}

theorem scalar_mean (hx : x ≠ 0) (rat : (d:ℝ)*y=(n:ℝ)*x)
    (hm : 2*ev x y u*ev x y t = ev x y v*(ev x y u+ev x y t)) :
    2*proj d n u*proj d n t = proj d n v*(proj d n u+proj d n t) := by
  have he : 2*(proj d n u:ℝ)*proj d n t = (proj d n v:ℝ)*(proj d n u+proj d n t) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hx)
    calc
      _ = 2*(x*proj d n u)*(x*proj d n t) := by ring
      _ = (d:ℝ)^2*(2*ev x y u*ev x y t) := by rw [← scale rat,← scale rat]; ring
      _ = (x*proj d n v)*(x*proj d n u+x*proj d n t) := by
        rw [hm,← scale rat,← scale rat,← scale rat]
        ring
      _ = _ := by ring
  exact_mod_cast he

theorem divisible (hx : x ≠ 0) (sm : Sample x y d n)
    (hm : 2*ev x y (add a l)*ev x y (add c l) =
      ev x y (add b l)*(ev x y (add a l)+ev x y (add c l))) :
    ¬indivisible d n a b l = true := by
  intro bad
  obtain ⟨rat,miss⟩ := Bool.and_eq_true_iff.mp bad
  have rel := (sm.2.2 (by simpa using rat)).2
  have eq := scalar_mean hx rel hm
  apply bne_iff_ne.mp miss
  apply Int.emod_eq_zero_of_dvd
  refine ⟨proj d n (add c l),?_⟩
  calc
    _ = proj d n (add b l)*(proj d n (add a l)+proj d n (add c l)) -
        proj d n (add b l)*proj d n (add c l) := by ring
    _ = _ := by rw [← eq]; ring

theorem scalar_pole (hx : x ≠ 0) (rat : (d:ℝ)*y=(n:ℝ)*x)
    (hp : ev x y u*ev x y v*ev x y t = ev x y a*ev x y b*ev x y c) :
    proj d n u*proj d n v*proj d n t = proj d n a*proj d n b*proj d n c := by
  have triple (j k m : V) :
      x^3*((proj d n j:ℝ)*proj d n k*proj d n m) =
      (d:ℝ)^3*(ev x y j*ev x y k*ev x y m) := by
    calc
      _ = x*proj d n j*(x*proj d n k)*(x*proj d n m) := by ring
      _ = _ := by rw [← scale rat,← scale rat,← scale rat]; ring
  have he : (proj d n u:ℝ)*proj d n v*proj d n t =
      (proj d n a:ℝ)*proj d n b*proj d n c := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hx)
    rw [triple,triple,hp]
  exact_mod_cast he

theorem mismatch_false (hx : x ≠ 0) (sm : Sample x y d n)
    (hm : 2*ev x y (add a l)*ev x y (add c l) =
      ev x y (add b l)*(ev x y (add a l)+ev x y (add c l)))
    (hp : ev x y (sub u v)*ev x y (sub z a)*ev x y (add b l) =
      ev x y (sub u t)*ev x y (sub b a)*ev x y (add z l))
    (bad : mismatch d n u v t a b c z l = true) : False := by
  unfold mismatch at bad
  split at bad
  · rename_i gen
    exact cut_sound hx (sm.2.1 gen)
      (by rw [eval_mean,hm,sub_self]) (by rw [eval_pole,hp,sub_self]) bad
  · rename_i ht
    have rat := (sm.2.2 (by simpa using ht)).2
    have pole_eq := scalar_pole hx rat hp
    simp only [proj_sub] at pole_eq
    simp only [Bool.or_eq_true,bne_iff_ne] at bad
    exact bad.elim (fun f => f (scalar_mean hx rat hm)) (fun f => f pole_eq)

end Second.AP.Panel
end

-- SecondTierContacts
section
namespace Second.AP.Panel
open Finset
open scoped Classical

variable {P : Panel} (shape : P.table)

def Cover (P : Panel) (S : Finset ℝ) (x y m : ℝ) : Prop :=
  ∀ z, z ∈ S ↔ ∃ u ∈ P.pts, m+ev x y u = z

def Faithful (P : Panel) (x y : ℝ) : Prop :=
  ∀ u ∈ P.dd, ∀ v ∈ P.dd, ev x y u = ev x y v → u=v

def Site (P : Panel) (x y m : ℝ) (d n : Int) (a : ℝ) (i : Nat) : Prop :=
  i < width d n ∧ (i : Int) ∉ P.points d n ∧
  ((i=0 ∧ ∀ u, ext u → a ≠ m+ev x y u) ∨
    ∃ u, ext u ∧ a=m+ev x y u ∧ (i:Int)=position d n u)

variable {x y m a b : ℝ} {d n : Int} {S : Finset ℝ} {i j : Nat}

include shape in
theorem site_exists (h : Same x y d n) (hs : Cover P S x y m) (ha : a ∉ S) :
    ∃ i, Site P x y m d n a i := by
  by_cases active : ∃ u, ext u ∧ a=m+ev x y u
  · obtain ⟨u,hu,eq⟩ := active
    have bounds := position_bounds d n hu
    refine ⟨(position d n u).toNat,by omega,?_,.inr ⟨u,hu,eq,by omega⟩⟩
    intro mem
    obtain ⟨v,hv,evv⟩ := List.mem_map.mp mem
    have same := (position_eq h (pts_ext shape hv) hu).mp (by omega)
    exact ha ((hs _).mpr ⟨v,hv,by rw [same,← eq]⟩)
  refine ⟨0,by unfold width; omega,?_,.inl ⟨rfl,fun u hu eq => active ⟨u,hu,eq⟩⟩⟩
  intro mem
  have impossible := (points_bounds shape d n _ mem).1
  omega

theorem at_site (h : Same x y d n) (p : Site P x y m d n a i) {u : V}
    (hu : ext u) (eq : a=m+ev x y u) : (i:Int)=position d n u ∧ i≠0 := by
  rcases p.2.2 with ⟨_,absent⟩|⟨v,hv,evv,ix⟩
  · exact (absent u hu eq).elim
  have e := (position_eq h hv hu).mpr (add_left_cancel (evv.symm.trans eq))
  have bounds := position_bounds d n hu
  exact ⟨ix.trans e,by omega⟩

theorem site_eq (h : Same x y d n) (p : Site P x y m d n a i) (q : Site P x y m d n b i)
    (hi : i ≠ 0) : a=b := by
  obtain ⟨u,hu,eq,iu⟩ := p.2.2.resolve_left (fun x => hi x.1)
  obtain ⟨v,hv,eq',iv⟩ := q.2.2.resolve_left (fun x => hi x.1)
  rw [eq,eq',(position_eq h hu hv).mp (iu.symm.trans iv)]

include shape in
theorem left_contact (h : Same x y d n) (hs : Cover P S x y m) (p : Site P x y m d n a i)
    {t : V} (ht : t ∈ P.dd) (hit : a+ev x y t ∈ S) :
    (i:Int)+proj d n t ∈ P.points d n ∧ i ≠ 0 := by
  obtain ⟨u,hu,eq⟩ := (hs _).mp hit
  obtain ⟨idx,nz⟩ := at_site h p (ext_sub shape hu ht) (by rw [ev_sub]; linarith)
  refine ⟨List.mem_map.mpr ⟨u,hu,?_⟩,nz⟩
  rw [idx]
  unfold position
  rw [proj_sub]
  omega

include shape in
theorem neg_dd {t : V} (ht : t ∈ P.dd) : (-t.1,-t.2) ∈ P.dd := by
  obtain ⟨u,hu,v,hv,rfl⟩ := shape.2.2.1 t ht
  have eq : (-(sub u v).1,-(sub u v).2) = sub v u := by
    simp only [sub,Int.neg_sub]
  rw [eq]
  exact shape.2.1 v hv u hu

include shape in
theorem right_contact (h : Same x y d n) (hs : Cover P S x y m) (q : Site P x y m d n b j)
    {t : V} (ht : t ∈ P.dd) (hit : b-ev x y t ∈ S) :
    (j:Int)-proj d n t ∈ P.points d n ∧ j ≠ 0 := by
  have eq : ev x y (-t.1,-t.2) = -ev x y t := by simp only [ev,Int.cast_neg]; ring
  have eq' : proj d n (-t.1,-t.2) = -proj d n t := by simp only [proj,Int.neg_mul]; omega
  rw [sub_eq_add_neg,← eq] at hit
  rw [sub_eq_add_neg,← eq']
  exact left_contact shape h hs q (neg_dd shape ht) hit

include shape in
theorem edge (h : Same x y d n) (p : Site P x y m d n a i) (q : Site P x y m d n b j)
    (hi : i ≠ 0) (hj : j ≠ 0) {t : V} (ht : t ∈ P.rep) (hit : ev x y t = b-a) :
    proj d n t = (j:Int)-i := by
  obtain ⟨u,hu,eu,iu⟩ := p.2.2.resolve_left (fun z => hi z.1)
  obtain ⟨v,hv,evv,iv⟩ := q.2.2.resolve_left (fun z => hj z.1)
  have smallEq : small (sub (sub v u) t) := by
    have bound := shape.2.2.2.2.2.2.2.2.2.1 t ht
    unfold ext at hu hv
    simp only [small,sub]
    omega
  have linear := (h _ smallEq).mp (by rw [ev_sub,ev_sub]; linarith)
  rw [proj_sub,proj_sub] at linear
  rw [iu,iv]
  unfold position
  omega

include shape in
theorem occurrence (hs : Cover P S x y m) (inj : Faithful P x y) {t : V} (ht : t ∈ P.dd) :
    Pairs.occ S (ev x y t) ≤ (P.pairs t).length := by
  let f := fun v => m + ev x y v
  have le : (S.filter fun z => z+ev x y t ∈ S) ⊆ (P.pairs t).toFinset.image f := by
    intro z hz
    obtain ⟨mem₁,mem₂⟩ := mem_filter.mp hz
    obtain ⟨u,hu,eu⟩ := (hs _).mp mem₁
    obtain ⟨v,hv,evv⟩ := (hs _).mp mem₂
    have eq := inj _ (shape.2.1 v hv u hu) t ht (by rw [ev_sub]; linarith)
    refine mem_image.mpr ⟨u,List.mem_toFinset.mpr ?_,eu⟩
    exact List.mem_filter.mpr ⟨hu,List.any_eq_true.mpr ⟨v,hv,beq_iff_eq.mpr eq⟩⟩
  exact (card_le_card le).trans (card_image_le.trans (List.toFinset_card_le _))

include shape in
theorem label (hs : Cover P S x y m) {t : ℝ} (mem : ∃ z ∈ S, z+t ∈ S) :
    ∃ u ∈ P.dd, ev x y u = t := by
  obtain ⟨z,hz,hit⟩ := mem
  obtain ⟨u,hu,eu⟩ := (hs _).mp hz
  obtain ⟨v,hv,evv⟩ := (hs _).mp hit
  exact ⟨sub v u,shape.2.1 v hv u hu,by rw [ev_sub]; linarith⟩

include shape in
theorem available (h : Same x y d n) (hs : Cover P S x y m) (inj : Faithful P x y)
    (p : Site P x y m d n a i) (q : Site P x y m d n b j)
    {t : ℝ} (nz : t ≠ 0) (mem : ∃ z ∈ S, z+t ∈ S)
    (rich : 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card)
    (anchors : (i≠0 ∧ j≠0) ∨ t≠b-a) :
    (∃ u ∈ P.dd, proj d n u ∈ P.palette d n i j ∧ P.direct d n i j u = true ∧ ev x y u=t) ∧ (i≠0 ∨ j≠0) := by
  obtain ⟨u,hu,rfl⟩ := label shape hs mem
  have le := occurrence shape hs inj hu
  have split : u ∈ P.rep ∨ u ∈ P.lone := by
    rcases List.mem_cons.mp hu with he|he
    · exact (nz (by rw [he]; simp [ev])).elim
    exact List.mem_append.mp he
  rcases split with hr|hk
  · rw [shape.2.2.2.1 u hr] at le
    have entry := Matrix.legal_rep (k := P.lone.map (proj d n)) (s := P.points d n)
      p.1 q.1 (List.mem_map.mpr ⟨u,hr,rfl⟩ : proj d n u ∈ P.rep.map (proj d n))
    by_cases eq : ev x y u = b-a
    · obtain ⟨hi,hj⟩ := anchors.resolve_right (fun e => e eq)
      have t := edge shape h p q hi hj hr eq
      exact ⟨⟨u,hu,entry (.inr (.inr t)),by simp [direct,hr,t],rfl⟩,.inl hi⟩
    rcases (Pairs.contacts rich (by omega)).1 eq with ha|hb
    · obtain ⟨l,hi⟩ := left_contact shape h hs p hu ha
      exact ⟨⟨u,hu,entry (.inl l),by simp [direct,hr,l],rfl⟩,.inl hi⟩
    · obtain ⟨r,hj⟩ := right_contact shape h hs q hu hb
      exact ⟨⟨u,hu,entry (.inr (.inl r)),by simp [direct,hr,r],rfl⟩,.inr hj⟩
  rw [shape.2.2.2.2.1 u hk] at le
  obtain ⟨_,ha,hb⟩ := (Pairs.contacts rich (by omega)).2 (by omega)
  obtain ⟨l,hi⟩ := left_contact shape h hs p hu ha
  obtain ⟨r,_⟩ := right_contact shape h hs q hu hb
  exact ⟨⟨u,hu,Matrix.legal_lone p.1 q.1 (List.mem_map.mpr ⟨u,hk,rfl⟩) l r,
    by simp [direct,l,r],rfl⟩,.inl hi⟩

end Second.AP.Panel
end

-- SecondTierAPPole
section
namespace Second.AP

theorem mean_id {s t r a b c L K : ℝ} (k : K ≠ 0) (l : L ≠ 0)
    (ap : s-t=t-r) (fa : s*(a+L)=K*a) (fb : t*(b+L)=K*b) (fc : r*(c+L)=K*c) :
    2*(a+L)*(c+L)=(b+L)*((a+L)+(c+L)) := by
  apply mul_left_cancel₀ (mul_ne_zero k l)
  calc
    _ = K*L*((a-b)*(c+L)-(b-c)*(a+L)+(b+L)*((a+L)+(c+L))) := by ring
    _ = K*L*(a-b)*(c+L)-K*L*(b-c)*(a+L)+K*L*((b+L)*((a+L)+(c+L))) := by ring
    _ = _ := by rw [← Matrix.difference fa fb,← Matrix.difference fb fc,ap]; ring

theorem pole_id {s t r a b z L K : ℝ} (reg : a ≠ -L)
    (fa : s*(a+L)=K*a) (fb : t*(b+L)=K*b) (fz : r*(z+L)=K*z) :
    (s-t)*(z-a)*(b+L)=(s-r)*(b-a)*(z+L) := by
  have ne : a+L ≠ 0 := fun e => reg (eq_neg_of_add_eq_zero_left e)
  apply mul_left_cancel₀ ne
  calc
    _ = (s-t)*(a+L)*(b+L)*(z-a) := by ring
    _ = (s-r)*(a+L)*(z+L)*(b-a) := by
      rw [Matrix.difference fa fb,Matrix.difference fa fz]
      ring
    _ = _ := by ring

end Second.AP
end

-- SecondTierPanelLaw
section
namespace Second.AP.Panel
open Finset
open scoped Classical

variable {P : Panel} {x y m L K : ℝ} {d n : Int} {S C : Finset ℝ}
  {f : ℝ → ℝ} {labels : List V} {l : V}

noncomputable def source (x y m : ℝ) (u : V) : ℝ := m+ev x y u

theorem source_inj (shape : P.table) (inj : Faithful P x y)
    {u v : V} (hu : u ∈ P.pts) (hv : v ∈ P.pts) :
    source x y m u = source x y m v → u=v := by
  intro eq
  have ev_eq : ev x y u = ev x y v := add_left_cancel eq
  have same := inj (sub u v) (shape.2.1 u hu v hv) (0,0) List.mem_cons_self
    (by rw [ev_sub,ev_eq]; simp [ev])
  apply Prod.ext <;> simp only [sub,Prod.mk.injEq] at same <;> omega

theorem fails_false (shape : P.table) (hx : x ≠ 0) (sm : Sample x y d n)
    (hs : Cover P S x y m) (inj : Faithful P x y)
    (im : S.image f = C) (fi : Set.InjOn f ↑S)
    (law : ∀ t ∈ S, t*(f t+L) = K*f t)
    (nz : L ≠ 0) (kn : K ≠ 0) (safe : ∀ t ∈ C, t ≠ -L)
    (eqL : ev x y l = L) (eqC : C = (labels.map (ev x y)).toFinset)
    (failure : P.failed d n l labels = true) : False := by
  let src := source x y m
  have mem (u : V) (hu : u ∈ P.pts) : src u ∈ S := (hs _).mpr ⟨u,hu,rfl⟩
  have hit (u : V) (hu : u ∈ P.pts) : f (src u) ∈ C := by
    rw [← im]
    exact mem_image_of_mem f (mem u hu)
  have chosen (u : V) (hu : u ∈ P.pts) : ∃ a ∈ labels, ev x y a = f (src u) :=
    List.mem_map.mp (List.mem_toFinset.mp (eqC ▸ hit u hu : f (src u) ∈ (labels.map (ev x y)).toFinset))
  have sep {u v a b : V} (hu : u ∈ P.pts) (hv : v ∈ P.pts) (ne : u ≠ v)
      (ea : ev x y a = f (src u)) (eb : ev x y b = f (src v)) : a ≠ b := by
    intro eq
    exact ne (source_inj (m := m) shape inj hu hv (fi (mem u hu) (mem v hv) (by rw [← ea,← eb,eq])))
  obtain ⟨hu,hv,hw,uv,uw,vw,prog,rest⟩ := shape.2.2.2.2.2.2.2.2.2.2
  obtain ⟨a,ha,ea⟩ := chosen _ hu
  obtain ⟨b,hb,eb⟩ := chosen _ hv
  obtain ⟨c,hc,ec⟩ := chosen _ hw
  have ap : src P.u-src P.v = src P.v-src P.w := by
    have h := congrArg (ev x y) prog
    rw [ev_sub,ev_sub] at h
    unfold src source
    linarith
  have ma := mean_id kn nz ap (law _ (mem _ hu)) (law _ (mem _ hv)) (law _ (mem _ hw))
  have ma' : 2*ev x y (add a l)*ev x y (add c l) =
      ev x y (add b l)*(ev x y (add a l)+ev x y (add c l)) := by
    simp only [ev_add,ea,eb,ec,eqL]
    exact ma
  simp only [failed,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,beq_iff_eq] at failure
  have bad := (failure _ ha _ hb).resolve_left
    (fun e => e.elim (sep hu hv uv ea eb) (divisible hx sm ma'))
  obtain ⟨t,ht,allz⟩ := (bad _ hc).resolve_left
    (fun e => e.elim (sep hu hw uw ea ec).symm (sep hv hw vw eb ec).symm)
  obtain ⟨memt,tu,tv,tw⟩ := rest t ht
  obtain ⟨z,hz,ez⟩ := chosen _ memt
  have mis := (allz z hz).resolve_left (fun e =>
    e.elim (fun h => h.elim (sep memt hu tu ez ea) (sep memt hv tv ez eb)) (sep memt hw tw ez ec))
  have po := pole_id (safe _ (hit _ hu)) (law _ (mem _ hu)) (law _ (mem _ hv)) (law _ (mem _ memt))
  refine mismatch_false hx sm ma' ?_ mis
  · have subeq (u v : V) : ev x y (sub u v) = src u-src v := by
      rw [ev_sub]
      unfold src source
      ring
    rw [subeq P.u P.v,subeq P.u t,ev_sub,ev_sub,ev_add,ev_add,ea,eb,ez,eqL]
    exact po

end Second.AP.Panel
end

-- SecondTierPanelBlock
section
namespace Second.AP.Panel
open Finset
open scoped Classical

variable {P : Panel} {x y m a b L K : ℝ} {d n : Int} {S C : Finset ℝ}
  {f : ℝ → ℝ} {labels : List V} {u v l : V}

theorem sum_eq (x y : ℝ) (labels : List V) (nd : (labels.map (ev x y)).Nodup) :
    ev x y (sumV labels) = (labels.map (ev x y)).toFinset.sum id := by
  induction labels with
  | nil => simp [sumV,ev]
  | cons u us ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have fresh : ev x y u ∉ (us.map (ev x y)).toFinset :=
      fun mem => nd.1 (List.mem_toFinset.mp mem)
    rw [sumV,ev_add,ih nd.2,List.map_cons,List.toFinset_cons,sum_insert fresh,id_eq]

theorem thin_false (hx : x ≠ 0) (sm : Sample x y d n) (hs : Cover P S x y m)
    (ha : a=m+ev x y u) (hb : b=m+ev x y v) (eq : ev x y l = L)
    (wide : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (bad : P.thin d n u v l = true) : False := by
  let opts := (u :: P.pts).filter (P.reaches d n v l)
  have lim : opts.length ≤ 1 := of_decide_eq_true bad
  have rep {r t : ℝ} {w : V} (ht : t=m+ev x y w) (h : r ∈ insert t S) :
      ∃ s ∈ w :: P.pts, m+ev x y s = r := by
    rcases mem_insert.mp h with he|mem
    · exact ⟨w,List.mem_cons_self,ht.symm.trans he.symm⟩
    obtain ⟨s,hs',he⟩ := (hs _).mp mem
    exact ⟨s,List.mem_cons_of_mem _ hs',he⟩
  have subA : ((insert a S).filter fun z => z+L ∈ insert b S) ⊆
      opts.toFinset.image (source x y m) := by
    intro r hr
    obtain ⟨inA,inB⟩ := mem_filter.mp hr
    obtain ⟨s,hs',es⟩ := rep ha inA
    obtain ⟨t,ht',et⟩ := rep hb inB
    refine mem_image.mpr ⟨s,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨hs',?_⟩),es⟩
    have eq' : ev x y (sub (sub t s) l) = 0 := by rw [ev_sub,ev_sub]; linarith
    unfold reaches
    split
    · refine List.any_eq_true.mpr ⟨t,ht',?_⟩
      have no : ¬no_zero d n (sub (sub t s) l) = true :=
        fun off => exclude_zero hx sm off eq'
      simpa using no
    · rename_i ht
      obtain ⟨hd,rel⟩ := sm.2.2 (by simpa using ht)
      have z := (same_ratio hx hd rel _).mp eq'
      rw [proj_sub,proj_sub] at z
      exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨t,ht',by omega⟩)
  have h := wide.trans ((card_le_card subA).trans (card_image_le.trans opts.toFinset_card_le))
  omega

theorem blocked_false (shape : P.table) (hx : x ≠ 0) (sm : Sample x y d n)
    (hs : Cover P S x y m) (inj : Faithful P x y)
    (im : S.image f = C) (fi : Set.InjOn f ↑S)
    (law : ∀ t ∈ S, t*(f t+L) = K*f t)
    (nz : L ≠ 0) (kn : K ≠ 0) (safe : ∀ t ∈ C, t ≠ -L)
    (ha : a=m+ev x y u) (hb : b=m+ev x y v) (bal : b-a = L+C.sum id)
    (wide : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (eqC : C = (labels.map (ev x y)).toFinset) (nd : (labels.map (ev x y)).Nodup)
    (bad : P.blocked d n u v labels = true) : False := by
  have eqL : ev x y (sub (sub v u) (sumV labels)) = L := by
    rw [ev_sub,ev_sub,sum_eq _ _ _ nd,← eqC]
    linarith
  simp only [blocked,Bool.or_eq_true,List.any_eq_true] at bad
  rcases bad with ((zero|pole)|thin)|fail
  · exact nz (eqL.symm.trans (force_zero hx sm zero))
  · obtain ⟨t,ht,eq⟩ := pole
    have mem : ev x y t ∈ C := by
      rw [eqC]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have z := force_zero hx sm eq
    rw [ev_add,eqL] at z
    exact safe _ mem (eq_neg_of_add_eq_zero_left z)
  · exact thin_false hx sm hs ha hb eqL wide thin
  · exact fails_false shape hx sm hs inj im fi law nz kn safe eqL eqC fail

end Second.AP.Panel
end

-- SecondTierPanelOptions
section
namespace Second.AP.Panel
open Finset
open scoped Classical

variable {P : Panel} {x y m a b L K : ℝ} {d n : Int} {S C : Finset ℝ}
  {f : ℝ → ℝ} {e : Matrix.Quad} {i j : Nat}

theorem choices_eq (n : Nat) (xs : List V) : choices n xs = xs.sublistsLen n := by
  induction xs generalizing n with
  | nil => cases n <;> simp [choices]
  | cons x xs ih => cases n <;> simp [choices,ih]

def Fits (P : Panel) (x y : ℝ) (d n : Int) (i j : Nat) (t : ℝ) : Prop :=
  ∃ u ∈ P.dd, proj d n u ∈ P.palette d n i j ∧ P.direct d n i j u = true ∧ ev x y u = t

theorem enough (shape : P.table) (h : Same x y d n) (inj : Faithful P x y)
    (all : ∀ t ∈ C, Fits P x y d n i j t) :
    C.card ≤ (P.palette d n i j).length := by
  let good := P.dd.toFinset.filter fun u => proj d n u ∈ P.palette d n i j
  have subC : C ⊆ good.image (ev x y) := by
    intro t ht
    obtain ⟨u,hu,legal,_,eq⟩ := all t ht
    exact mem_image.mpr ⟨u,mem_filter.mpr ⟨List.mem_toFinset.mpr hu,legal⟩,eq⟩
  have fi : Set.InjOn (proj d n) ↑good := by
    intro u hu v hv eq
    exact proj_faithful shape h inj u (List.mem_toFinset.mp (mem_filter.mp hu).1)
      v (List.mem_toFinset.mp (mem_filter.mp hv).1) eq
  have subg : good.image (proj d n) ⊆ (P.palette d n i j).toFinset := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact List.mem_toFinset.mpr (mem_filter.mp hv).2
  have count := card_le_card subg
  rw [card_image_iff.mpr fi] at count
  exact (card_le_card subC).trans (card_image_le.trans
    (count.trans (P.palette d n i j).toFinset_card_le))

theorem take_six (shape : P.table) (inj : Faithful P x y) (nc : C.card = 6)
    (all : ∀ t ∈ C, Fits P x y d n e.a e.b t) :
    ∃ labels ∈ (P.options d n e).sublistsLen 6,
      C = (labels.map (ev x y)).toFinset ∧ (labels.map (ev x y)).Nodup := by
  let labels := (P.options d n e).filter fun u => ev x y u ∈ C
  have fromD {u : V} (hu : u ∈ labels) : u ∈ P.dd :=
    (List.mem_filter.mp (List.mem_filter.mp hu).1).1
  have nd : (labels.map (ev x y)).Nodup :=
    List.Nodup.map_on (fun a ha b hb eq => inj a (fromD ha) b (fromD hb) eq)
      ((shape.1.filter _).filter _)
  have eq : C = (labels.map (ev x y)).toFinset := by
    ext z
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · intro hz
      obtain ⟨u,hu,_,hit,rfl⟩ := all z hz
      exact ⟨u,List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨hu,hit⟩,decide_eq_true hz⟩,rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hu).2
  rw [eq,List.toFinset_card_of_nodup nd,List.length_map] at nc
  exact ⟨labels,List.mem_sublistsLen.mpr ⟨List.filter_sublist,nc⟩,eq,nd⟩

theorem invalid_spec (bad : P.invalid d n e = true) :
    ext (arm e) ∧ ext (tip e) ∧ (e.a : Int) = position d n (arm e) ∧
    (e.b : Int) = position d n (tip e) ∧
    ∀ labels ∈ (P.options d n e).sublistsLen 6, P.blocked d n (arm e) (tip e) labels = true := by
  simp only [invalid,choices_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at bad
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := bad
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem located (h : Same x y d n) (p : Site P x y m d n a i)
    {u : V} (hu : ext u) (idx : (i:Int)=position d n u) : a=m+ev x y u := by
  have bounds := position_bounds d n hu
  obtain ⟨v,hv,evv,iv⟩ := p.2.2.resolve_left (fun h => by omega)
  exact evv.trans (congrArg (fun z => m+z) ((position_eq h hv hu).mp (iv.symm.trans idx)))

theorem invalid_false (shape : P.table) (hx : x ≠ 0) (sm : Sample x y d n)
    (hs : Cover P S x y m) (inj : Faithful P x y)
    (im : S.image f = C) (fi : Set.InjOn f ↑S)
    (law : ∀ t ∈ S, t*(f t+L) = K*f t)
    (nz : L ≠ 0) (kn : K ≠ 0) (safe : ∀ t ∈ C, t ≠ -L)
    (p : Site P x y m d n a e.a) (q : Site P x y m d n b e.b)
    (bal : b-a = L+C.sum id)
    (wide : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (nc : C.card = 6) (all : ∀ t ∈ C, Fits P x y d n e.a e.b t)
    (bad : P.invalid d n e = true) : False := by
  obtain ⟨hu,hv,iu,iv,blocked⟩ := invalid_spec bad
  obtain ⟨labels,mem,eq,nd⟩ := take_six (e := e) shape inj nc all
  exact blocked_false shape hx sm hs inj im fi law nz kn safe
    (located sm.1 p hu iu) (located sm.1 q hv iv) bal wide eq nd (blocked labels mem)

end Second.AP.Panel
end

-- SecondTierPanelHalf
section
namespace Second.AP.Panel

def checkedSide (p : Panel) (d n : Int) (es : List Matrix.Quad) (e : Matrix.Quad) : Bool :=
  if e.a ≤ e.b then p.invalid d n e
  else es.any fun f => f.a == e.b && f.b == e.a

def halfTest (p : Panel) (holes : Int → Int → List Matrix.Quad) (d n : Int) : Bool :=
  !(decide ((p.dd.map (proj d n)).Nodup)) ||
    (Matrix.axisCheck (width d n) (p.points d n) (p.rep.map (proj d n))
      (p.lone.map (proj d n)) (holes d n) && (holes d n).all (p.checkedSide d n (holes d n)))

theorem checked_pair {P : Panel} {d n : Int} {es : List Matrix.Quad} {e : Matrix.Quad}
    (check : es.all (P.checkedSide d n es) = true) (he : e ∈ es) :
    P.invalid d n e = true ∨ ∃ f : Matrix.Quad, f.a = e.b ∧ f.b = e.a ∧ P.invalid d n f = true := by
  have tested := List.all_eq_true.mp check
  have h := tested e he
  unfold checkedSide at h
  split at h
  · exact .inl h
  · rename_i gt
    obtain ⟨f,hf,eq⟩ := List.any_eq_true.mp h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp eq
    have ha := eq_of_beq a
    have hb := eq_of_beq b
    have rev := tested f hf
    unfold checkedSide at rev
    rw [if_pos (by omega : f.a ≤ f.b)] at rev
    exact .inr ⟨f,ha,hb,rev⟩

end Second.AP.Panel
end

-- SecondTierPanelReflect
section
namespace Second.AP.Panel
open Finset
open scoped Classical

variable {P : Panel} {x y m a b L K : ℝ} {d n : Int} {S C : Finset ℝ}
  {f : ℝ → ℝ} {e : Matrix.Quad}

theorem reverse_count {A B : Finset ℝ} {t : ℝ} :
    (A.filter fun z => z+t ∈ B).card ≤ (B.filter fun z => z+(-t) ∈ A).card := by
  let T := A.filter fun z => z+t ∈ B
  have inj : Set.InjOn (fun z => z+t) ↑T := fun _ _ _ _ eq => add_right_cancel eq
  have subT : T.image (fun z => z+t) ⊆ B.filter (fun z => z+(-t) ∈ A) := by
    intro r hr
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    obtain ⟨mem,hit⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hit,by simpa using mem⟩
  have le := card_le_card subT
  rw [card_image_iff.mpr inj] at le
  exact le

theorem reversed_false (shape : P.table) (hx : x ≠ 0) (sm : Sample x y d n)
    (hs : Cover P S x y m) (inj : Faithful P x y)
    (im : S.image f = C) (fi : Set.InjOn f ↑S)
    (law : ∀ t ∈ S, t*(f t+L) = K*f t)
    (nz : L ≠ 0) (kn : K ≠ 0) (safe : ∀ t ∈ C, t ≠ -L)
    (p : Site P x y m d n a e.b) (q : Site P x y m d n b e.a)
    (ai : e.b ≠ 0) (bj : e.a ≠ 0) (bal : b-a = L+C.sum id)
    (wide : 2 ≤ ((insert a S).filter fun z => z+L ∈ insert b S).card)
    (nc : C.card = 6) (zero : 0 ∉ C)
    (inside : ∀ t ∈ C, ∃ u ∈ S, u+t ∈ S)
    (rich : ∀ t ∈ C, 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card)
    (bad : P.invalid d n e = true) : False := by
  let D := C.image (fun z => -z)
  let g := fun t => -f t
  have neginj : Set.InjOn (fun t : ℝ => -t) ↑C := fun _ _ _ _ eq => neg_injective eq
  have image : S.image g = D := by
    unfold D g
    rw [← im,image_image]
    rfl
  have gi : Set.InjOn g ↑S := fun _ hu _ hv eq => fi hu hv (neg_injective eq)
  have pole (t : ℝ) (ht : t ∈ S) : t*(g t+ -L) = K*g t := by
    unfold g
    calc
      _ = -(t*(f t+L)) := by ring
      _ = _ := by rw [law t ht]; ring
  have safe' (t : ℝ) (ht : t ∈ D) : t ≠ -(-L) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    exact fun eq => safe u hu (neg_injective eq)
  have bal' : a-b = -L+D.sum id := by
    have negsum : D.sum id = -C.sum id := by
      unfold D
      rw [sum_image neginj]
      exact Finset.sum_neg_distrib (fun x : ℝ => x)
    linarith
  have nd : D.card = 6 := (card_image_iff.mpr neginj).trans nc
  have all (t : ℝ) (ht : t ∈ D) : Fits P x y d n e.a e.b t := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    have reg : u ≠ 0 := fun eq => zero (eq ▸ hu)
    obtain ⟨z,hz,hit⟩ := inside u hu
    exact (available shape sm.1 hs inj q p (neg_ne_zero.mpr reg)
      ⟨z+u,hit,by simpa using hz⟩ ((rich u hu).trans reverse_count) (.inl ⟨bj,ai⟩)).1
  exact invalid_false (e := e) shape hx sm hs inj image gi pole (neg_ne_zero.mpr nz) kn safe'
    q p bal' (wide.trans reverse_count) nd all bad

end Second.AP.Panel
end

-- SecondTierPanelSound
section
namespace Second.AP.Panel
open Finset
open scoped Classical

variable {P : Panel} {x y m a b L : ℝ} {d n : Int} {S C : Finset ℝ} {i : Nat}

theorem impossible_diagonal (shape : P.table) (h : Same x y d n)
    (hs : Cover P S x y m) (inj : Faithful P x y)
    (nc : C.card = 6) (nz : 0 ∉ C) (ln : L ≠ 0) (inside : ∀ t ∈ C, ∃ z ∈ S, z+t ∈ S)
    (p : Site P x y m d n a i) (q : Site P x y m d n b i) (hi : i ≠ 0)
    (bal : b-a = L+C.sum id)
    (rich : ∀ t ∈ C, 3 ≤ ((insert a S).filter fun z => z+t ∈ insert b S).card)
    (few : (P.palette d n i i).length ≤ 6) (all : ∀ t ∈ C, Fits P x y d n i i t) :
    False := by
  have same := site_eq h p q hi
  subst b
  have sym (z : ℝ) (hz : z ∈ C) : -z ∈ C := by
    have ne : z≠0 := fun e => nz (e ▸ hz)
    have mem : ∃ u ∈ S, u+(-z) ∈ S := by
      obtain ⟨u,hu,hit⟩ := inside z hz
      exact ⟨u+z,hit,by simpa using hu⟩
    have extra : Fits P x y d n i i (-z) := (available shape h hs inj p q
      (neg_ne_zero.mpr ne) mem (P59.reverse_rich (rich z hz)) (.inl ⟨hi,hi⟩)).1
    have fits : ∀ t ∈ insert (-z) C, Fits P x y d n i i t := by
      intro t ht
      rcases mem_insert.mp ht with rfl|ht
      · exact extra
      exact all t ht
    have le := (enough shape h inj fits).trans few
    by_contra miss
    rw [card_insert_of_notMem miss,nc] at le
    omega
  rw [P59.balanced sym] at bal
  exact ln (by linarith)

set_option maxHeartbeats 1200000 in
theorem sound (shape : P.table) {holes : Int → Int → List Matrix.Quad}
    (book : ∀ d ∈ dens, ∀ n ∈ nums, P.test holes d n = true ∨ P.halfTest holes d n = true) :
    Refuted (P.pts.map lift) := by
  intro S C _ns nc nz inside L K ln kn f im fi law a b ha hb bal _A _B wide _perm target _loc r
  obtain ⟨x,y,m,hx,hs,inj⟩ := convert shape r
  obtain ⟨d,hd,n,hn,sm⟩ := pick (y := y) hx
  have h := sm.1
  obtain ⟨i,p⟩ := site_exists shape h hs ha
  obtain ⟨j,q⟩ := site_exists shape h hs hb
  have nd : (P.dd.map (proj d n)).Nodup := List.Nodup.map_on (proj_faithful shape h inj) shape.1
  have pass : Matrix.axisCheck (width d n) (P.points d n) (P.rep.map (proj d n))
      (P.lone.map (proj d n)) (holes d n) = true ∧
      ∀ e ∈ holes d n, P.invalid d n e = true ∨
        ∃ f : Matrix.Quad, f.a=e.b ∧ f.b=e.a ∧ P.invalid d n f = true := by
    rcases book d hd n hn with old|new
    · unfold test at old
      rw [decide_eq_true nd,Bool.not_true,Bool.false_or,Bool.and_eq_true] at old
      exact ⟨old.1,fun e he => .inl (List.all_eq_true.mp old.2 e he)⟩
    · unfold halfTest at new
      rw [decide_eq_true nd,Bool.not_true,Bool.false_or,Bool.and_eq_true] at new
      exact ⟨new.1,fun _ he => checked_pair new.2 he⟩
  have hs' (z : Int) (hz : z ∈ P.points d n) : 0 ≤ z ∧ z < (width d n:Int) :=
    ⟨(points_bounds shape d n _ hz).1.le,(points_bounds shape d n _ hz).2⟩
  have act : i≠0 ∧ j≠0 := by
    have many : 5 ≤ (C.erase (b-a)).card := by
      have le : C.card - 1 ≤ (C.erase (b-a)).card := pred_card_le_card_erase
      simpa only [nc] using le
    have all : ∀ t ∈ C.erase (b-a), Fits P x y d n i j t := by
      intro t ht
      obtain ⟨ne,mem⟩ := mem_erase.mp ht
      exact (available shape h hs inj p q (fun e => nz (e ▸ mem)) (inside t mem)
        (target t mem).2.1 (.inr ne)).1
    exact Matrix.axis_free p.1 q.1 hs' p.2.1 q.2.1 pass.1 (many.trans (enough shape h inj all))
  have all : ∀ t ∈ C, Fits P x y d n i j t := by
    intro t ht
    exact (available shape h hs inj p q (fun e => nz (e ▸ ht)) (inside t ht)
      (target t ht).2.1 (.inl act)).1
  have hes (e : Matrix.Quad) (mem : e ∈ holes d n) : e.a < width d n := by
    rcases pass.2 e mem with err|⟨v,_,eq,err⟩
    · obtain ⟨hu,_,idx,_⟩ := invalid_spec err
      have le := position_bounds d n hu
      omega
    · obtain ⟨_,hv,_,idx,_⟩ := invalid_spec err
      have le := position_bounds d n hv
      omega
  rcases Matrix.axis_or_exception p.1 q.1 hs' p.2.1 q.2.1 hes pass.1 with lim|⟨e,he,ei,ej⟩
  · have n6 := enough shape h inj all
    rw [nc] at n6
    have same := lim.2 n6
    subst j
    exact impossible_diagonal shape h hs inj nc nz ln inside p q act.1 bal
      (fun t ht => (target t ht).2.1) lim.1 all
  · rcases pass.2 e he with bad|⟨v,va,vb,bad⟩
    · subst i
      subst j
      exact invalid_false (e := e) shape hx sm hs inj im fi law ln kn
        (fun t ht => (target t ht).1) p q bal wide nc all bad
    · have pp : Site P x y m d n a v.b := by rw [vb,ei]; exact p
      have qq : Site P x y m d n b v.a := by rw [va,ej]; exact q
      exact reversed_false (e := v) shape hx sm hs inj im fi law ln kn
        (fun t ht => (target t ht).1) pp qq (by rw [vb,ei]; exact act.1)
        (by rw [va,ej]; exact act.2) bal wide nc nz inside (fun t ht => (target t ht).2.1) bad

end Second.AP.Panel
end

-- SecondTierP63Panel
section
namespace Second.P63
open AP

def panel : Panel := ⟨[(0, 0), (1, 0), (0, 1), (-3, 2), (-1, 2), (-1, 0)],
  [(-1, 0), (1, 0), (1, -1), (2, -2), (2, 0), (-1, 1), (-2, 0), (-2, 2)],
  [(0, -1), (3, -2), (1, -2), (4, -2), (0, 1), (3, -1), (1, 1), (-3, 2), (-4, 2), (-3, 1), (-1, 2), (0, 2), (-1, -1), (0, -2)],
  (1, 0), (0, 0), (-1, 0), [(0, 1), (-3, 2), (-1, 2)]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
theorem valid : panel.table := by
  unfold Panel.table
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def holes1 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨48,34,-2,1,-2,2⟩,⟨34,48,-2,2,-2,1⟩] else
  if n == -13 then [⟨45,32,-2,1,-2,2⟩,⟨32,45,-2,2,-2,1⟩] else
  if n == -12 then [⟨42,30,-2,1,-2,2⟩,⟨30,42,-2,2,-2,1⟩] else
  if n == -11 then [⟨39,28,-2,1,-2,2⟩,⟨28,39,-2,2,-2,1⟩] else
  if n == -10 then [⟨36,26,-2,1,-2,2⟩,⟨26,36,-2,2,-2,1⟩] else
  if n == -9 then [⟨33,24,-2,1,-2,2⟩,⟨24,33,-2,2,-2,1⟩] else
  if n == -8 then [⟨30,22,-2,1,-2,2⟩,⟨22,30,-2,2,-2,1⟩] else
  if n == -7 then [⟨27,20,-2,1,-2,2⟩,⟨20,27,-2,2,-2,1⟩] else
  if n == -6 then [⟨24,18,-2,1,-2,2⟩,⟨18,24,-2,2,-2,1⟩] else
  if n == -5 then [⟨19,25,1,2,2,1⟩,⟨25,19,2,1,1,2⟩,⟨25,21,2,1,-2,1⟩,⟨21,25,-2,1,2,1⟩,⟨21,16,-2,1,-2,2⟩,⟨16,21,-2,2,-2,1⟩] else
  if n == -4 then [⟨16,21,0,2,1,1⟩,⟨16,22,0,2,2,1⟩,⟨21,16,1,1,0,2⟩,⟨21,18,1,1,-2,1⟩,⟨22,16,2,1,0,2⟩,⟨22,18,2,1,-2,1⟩,⟨22,14,2,1,-2,2⟩,⟨18,21,-2,1,1,1⟩,⟨18,22,-2,1,2,1⟩,⟨18,14,-2,1,-2,2⟩,⟨14,22,-2,2,2,1⟩,⟨14,18,-2,2,-2,1⟩] else
  if n == 6 then [⟨27,24,1,1,-2,1⟩,⟨22,28,2,0,2,1⟩,⟨28,22,2,1,2,0⟩,⟨28,23,2,1,3,0⟩,⟨28,24,2,1,-2,1⟩,⟨23,28,3,0,2,1⟩,⟨18,24,4,-1,-2,1⟩,⟨24,27,-2,1,1,1⟩,⟨24,28,-2,1,2,1⟩,⟨24,18,-2,1,4,-1⟩,⟨24,30,-2,1,-2,2⟩,⟨30,24,-2,2,-2,1⟩] else
  if n == 7 then [⟨31,25,2,1,3,0⟩,⟨31,27,2,1,-2,1⟩,⟨25,31,3,0,2,1⟩,⟨27,31,-2,1,2,1⟩,⟨27,34,-2,1,-2,2⟩,⟨34,27,-2,2,-2,1⟩] else
  if n == 8 then [⟨30,38,-2,1,-2,2⟩,⟨38,30,-2,2,-2,1⟩] else
  if n == 9 then [⟨33,42,-2,1,-2,2⟩,⟨42,33,-2,2,-2,1⟩] else
  if n == 10 then [⟨36,46,-2,1,-2,2⟩,⟨46,36,-2,2,-2,1⟩] else
  if n == 11 then [⟨39,50,-2,1,-2,2⟩,⟨50,39,-2,2,-2,1⟩] else
  if n == 12 then [⟨42,54,-2,1,-2,2⟩,⟨54,42,-2,2,-2,1⟩] else
  if n == 13 then [⟨45,58,-2,1,-2,2⟩,⟨58,45,-2,2,-2,1⟩] else
  if n == 14 then [⟨48,62,-2,1,-2,2⟩,⟨62,48,-2,2,-2,1⟩] else
  if n == 15 then [⟨51,66,-2,1,-2,2⟩,⟨66,51,-2,2,-2,1⟩] else
  []

def holes2 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨53,39,-2,1,-2,2⟩,⟨39,53,-2,2,-2,1⟩] else
  if n == -13 then [⟨50,37,-2,1,-2,2⟩,⟨37,50,-2,2,-2,1⟩] else
  if n == -12 then [⟨47,35,-2,1,-2,2⟩,⟨35,47,-2,2,-2,1⟩] else
  if n == -11 then [⟨44,33,-2,1,-2,2⟩,⟨33,44,-2,2,-2,1⟩] else
  if n == -10 then [⟨37,49,1,2,2,1⟩,⟨49,37,2,1,1,2⟩,⟨49,41,2,1,-2,1⟩,⟨41,49,-2,1,2,1⟩,⟨41,31,-2,1,-2,2⟩,⟨31,41,-2,2,-2,1⟩] else
  if n == -9 then [⟨38,29,-2,1,-2,2⟩,⟨29,38,-2,2,-2,1⟩] else
  if n == -8 then [⟨31,41,0,2,1,1⟩,⟨31,43,0,2,2,1⟩,⟨41,31,1,1,0,2⟩,⟨41,35,1,1,-2,1⟩,⟨43,31,2,1,0,2⟩,⟨43,35,2,1,-2,1⟩,⟨43,27,2,1,-2,2⟩,⟨35,41,-2,1,1,1⟩,⟨35,43,-2,1,2,1⟩,⟨35,27,-2,1,-2,2⟩,⟨27,43,-2,2,2,1⟩,⟨27,35,-2,2,-2,1⟩] else
  if n == -7 then [⟨32,25,-2,1,-2,2⟩,⟨25,32,-2,2,-2,1⟩] else
  if n == -5 then [⟨26,21,-2,1,-2,2⟩,⟨21,26,-2,2,-2,1⟩] else
  if n == -3 then [⟨21,23,0,2,1,2⟩,⟨26,28,1,1,2,1⟩,⟨23,21,1,2,0,2⟩,⟨23,20,1,2,-2,1⟩,⟨23,17,1,2,-2,2⟩,⟨23,30,1,2,0,-1⟩,⟨20,23,-2,1,1,2⟩,⟨20,17,-2,1,-2,2⟩,⟨17,23,-2,2,1,2⟩,⟨17,20,-2,2,-2,1⟩,⟨28,26,2,1,1,1⟩,⟨30,23,0,-1,1,2⟩] else
  if n == 7 then [⟨33,35,2,0,3,0⟩,⟨33,39,2,0,-2,2⟩,⟨35,33,3,0,2,0⟩,⟨32,39,-2,1,-2,2⟩,⟨39,33,-2,2,2,0⟩,⟨39,32,-2,2,-2,1⟩] else
  if n == 9 then [⟨38,47,-2,1,-2,2⟩,⟨47,38,-2,2,-2,1⟩] else
  if n == 11 then [⟨44,55,-2,1,-2,2⟩,⟨55,44,-2,2,-2,1⟩] else
  if n == 12 then [⟨53,47,1,1,-2,1⟩,⟨43,55,2,0,2,1⟩,⟨55,43,2,1,2,0⟩,⟨55,45,2,1,3,0⟩,⟨55,47,2,1,-2,1⟩,⟨45,55,3,0,2,1⟩,⟨35,47,4,-1,-2,1⟩,⟨47,53,-2,1,1,1⟩,⟨47,55,-2,1,2,1⟩,⟨47,35,-2,1,4,-1⟩,⟨47,59,-2,1,-2,2⟩,⟨59,47,-2,2,-2,1⟩] else
  if n == 13 then [⟨50,63,-2,1,-2,2⟩,⟨63,50,-2,2,-2,1⟩] else
  if n == 14 then [⟨61,49,2,1,3,0⟩,⟨61,53,2,1,-2,1⟩,⟨49,61,3,0,2,1⟩,⟨53,61,-2,1,2,1⟩,⟨53,67,-2,1,-2,2⟩,⟨67,53,-2,2,-2,1⟩] else
  if n == 15 then [⟨56,71,-2,1,-2,2⟩,⟨71,56,-2,2,-2,1⟩] else
  []

def holes3 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨58,44,-2,1,-2,2⟩,⟨44,58,-2,2,-2,1⟩] else
  if n == -13 then [⟨55,42,-2,1,-2,2⟩,⟨42,55,-2,2,-2,1⟩] else
  if n == -12 then [⟨46,61,0,2,1,1⟩,⟨46,64,0,2,2,1⟩,⟨61,46,1,1,0,2⟩,⟨61,52,1,1,-2,1⟩,⟨64,46,2,1,0,2⟩,⟨64,52,2,1,-2,1⟩,⟨64,40,2,1,-2,2⟩,⟨52,61,-2,1,1,1⟩,⟨52,64,-2,1,2,1⟩,⟨52,40,-2,1,-2,2⟩,⟨40,64,-2,2,2,1⟩,⟨40,52,-2,2,-2,1⟩] else
  if n == -11 then [⟨49,38,-2,1,-2,2⟩,⟨38,49,-2,2,-2,1⟩] else
  if n == -10 then [⟨46,36,-2,1,-2,2⟩,⟨36,46,-2,2,-2,1⟩] else
  if n == -8 then [⟨40,32,-2,1,-2,2⟩,⟨32,40,-2,2,-2,1⟩] else
  if n == -7 then [⟨37,30,-2,1,-2,2⟩,⟨30,37,-2,2,-2,1⟩] else
  if n == -5 then [⟨31,26,-2,1,-2,2⟩,⟨26,31,-2,2,-2,1⟩] else
  if n == -4 then [⟨28,24,-2,1,-2,2⟩,⟨24,28,-2,2,-2,1⟩] else
  if n == -2 then [⟨21,24,-1,3,0,3⟩,⟨24,21,0,3,-1,3⟩,⟨24,22,0,3,-2,1⟩,⟨22,24,-2,1,0,3⟩,⟨22,20,-2,1,-2,2⟩,⟨20,22,-2,2,-2,1⟩] else
  if n == 8 then [⟨40,48,-2,1,-2,2⟩,⟨48,40,-2,2,-2,1⟩] else
  if n == 10 then [⟨46,56,-2,1,-2,2⟩,⟨56,46,-2,2,-2,1⟩] else
  if n == 11 then [⟨49,60,-2,1,-2,2⟩,⟨60,49,-2,2,-2,1⟩] else
  if n == 13 then [⟨55,68,-2,1,-2,2⟩,⟨68,55,-2,2,-2,1⟩] else
  if n == 14 then [⟨58,72,-2,1,-2,2⟩,⟨72,58,-2,2,-2,1⟩] else
  []

def holes4 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨63,49,-2,1,-2,2⟩,⟨49,63,-2,2,-2,1⟩] else
  if n == -13 then [⟨60,47,-2,1,-2,2⟩,⟨47,60,-2,2,-2,1⟩] else
  if n == -11 then [⟨54,43,-2,1,-2,2⟩,⟨43,54,-2,2,-2,1⟩] else
  if n == -10 then [⟨51,41,-2,1,-2,2⟩,⟨41,51,-2,2,-2,1⟩] else
  if n == -9 then [⟨48,39,-2,1,-2,2⟩,⟨39,48,-2,2,-2,1⟩] else
  if n == -7 then [⟨42,35,-2,1,-2,2⟩,⟨35,42,-2,2,-2,1⟩] else
  if n == -6 then [⟨41,45,0,2,1,2⟩,⟨51,55,1,1,2,1⟩,⟨45,41,1,2,0,2⟩,⟨45,39,1,2,-2,1⟩,⟨45,33,1,2,-2,2⟩,⟨45,59,1,2,0,-1⟩,⟨39,45,-2,1,1,2⟩,⟨39,33,-2,1,-2,2⟩,⟨33,45,-2,2,1,2⟩,⟨33,39,-2,2,-2,1⟩,⟨55,51,2,1,1,1⟩,⟨59,45,0,-1,1,2⟩] else
  if n == -5 then [⟨36,31,-2,1,-2,2⟩,⟨31,36,-2,2,-2,1⟩] else
  if n == -3 then [⟨30,27,-2,1,-2,2⟩,⟨27,30,-2,2,-2,1⟩] else
  if n == -1 then [⟨21,25,-2,4,-1,4⟩,⟨25,21,-1,4,-2,4⟩,⟨24,23,-2,1,-2,2⟩,⟨23,24,-2,2,-2,1⟩,⟨31,35,0,2,1,2⟩,⟨35,31,1,2,0,2⟩] else
  if n == 9 then [⟨55,59,2,0,3,0⟩,⟨59,55,3,0,2,0⟩,⟨45,49,4,-2,5,-2⟩,⟨49,45,5,-2,4,-2⟩,⟨48,57,-2,1,-2,2⟩,⟨57,48,-2,2,-2,1⟩] else
  if n == 11 then [⟨54,65,-2,1,-2,2⟩,⟨65,54,-2,2,-2,1⟩] else
  if n == 13 then [⟨60,73,-2,1,-2,2⟩,⟨73,60,-2,2,-2,1⟩] else
  if n == 14 then [⟨65,69,2,0,3,0⟩,⟨65,77,2,0,-2,2⟩,⟨69,65,3,0,2,0⟩,⟨63,77,-2,1,-2,2⟩,⟨77,65,-2,2,2,0⟩,⟨77,63,-2,2,-2,1⟩] else
  if n == 15 then [⟨66,81,-2,1,-2,2⟩,⟨81,66,-2,2,-2,1⟩] else
  []

def holes5 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨68,54,-2,1,-2,2⟩,⟨54,68,-2,2,-2,1⟩] else
  if n == -13 then [⟨65,52,-2,1,-2,2⟩,⟨52,65,-2,2,-2,1⟩] else
  if n == -12 then [⟨62,50,-2,1,-2,2⟩,⟨50,62,-2,2,-2,1⟩] else
  if n == -11 then [⟨59,48,-2,1,-2,2⟩,⟨48,59,-2,2,-2,1⟩] else
  if n == -9 then [⟨53,44,-2,1,-2,2⟩,⟨44,53,-2,2,-2,1⟩] else
  if n == -8 then [⟨50,42,-2,1,-2,2⟩,⟨42,50,-2,2,-2,1⟩] else
  if n == -7 then [⟨47,40,-2,1,-2,2⟩,⟨40,47,-2,2,-2,1⟩] else
  if n == -6 then [⟨44,38,-2,1,-2,2⟩,⟨38,44,-2,2,-2,1⟩] else
  if n == -4 then [⟨38,34,-2,1,-2,2⟩,⟨34,38,-2,2,-2,1⟩] else
  if n == -3 then [⟨35,32,-2,1,-2,2⟩,⟨32,35,-2,2,-2,1⟩] else
  if n == -2 then [⟨32,30,-2,1,-2,2⟩,⟨30,32,-2,2,-2,1⟩] else
  if n == -1 then [⟨29,28,-2,1,-2,2⟩,⟨28,29,-2,2,-2,1⟩] else
  if n == 1 then [⟨27,31,-2,-1,-1,-2⟩,⟨29,30,-2,1,-2,2⟩,⟨30,29,-2,2,-2,1⟩,⟨31,27,-1,-2,-2,-1⟩,⟨37,41,0,-1,1,-2⟩,⟨41,37,1,-2,0,-1⟩] else
  if n == 2 then [⟨33,36,-1,-1,0,-2⟩,⟨32,34,-2,1,-2,2⟩,⟨34,32,-2,2,-2,1⟩,⟨34,36,-2,2,0,-2⟩,⟨36,33,0,-2,-1,-1⟩,⟨36,34,0,-2,-2,2⟩] else
  if n == 3 then [⟨39,41,0,-1,1,-2⟩,⟨35,38,-2,1,-2,2⟩,⟨35,41,-2,1,1,-2⟩,⟨38,35,-2,2,-2,1⟩,⟨38,41,-2,2,1,-2⟩,⟨41,39,1,-2,0,-1⟩,⟨41,35,1,-2,-2,1⟩,⟨41,38,1,-2,-2,2⟩,⟨41,48,1,-2,0,2⟩,⟨44,46,1,-1,2,-2⟩,⟨46,44,2,-2,1,-1⟩,⟨48,41,0,2,1,-2⟩] else
  if n == 4 then [⟨40,45,0,-1,1,-1⟩,⟨40,46,0,-1,2,-2⟩,⟨45,40,1,-1,0,-1⟩,⟨45,42,1,-1,-2,2⟩,⟨38,42,-2,1,-2,2⟩,⟨38,46,-2,1,2,-2⟩,⟨42,45,-2,2,1,-1⟩,⟨42,38,-2,2,-2,1⟩,⟨42,46,-2,2,2,-2⟩,⟨46,40,2,-2,0,-1⟩,⟨46,38,2,-2,-2,1⟩,⟨46,42,2,-2,-2,2⟩] else
  if n == 6 then [⟨47,50,1,-1,-2,2⟩,⟨46,52,2,-2,2,-1⟩,⟨46,51,2,-2,3,-2⟩,⟨46,50,2,-2,-2,2⟩,⟨52,46,2,-1,2,-2⟩,⟨51,46,3,-2,2,-2⟩,⟨44,50,-2,1,-2,2⟩,⟨50,47,-2,2,1,-1⟩,⟨50,46,-2,2,2,-2⟩,⟨50,44,-2,2,-2,1⟩,⟨50,56,-2,2,4,-2⟩,⟨56,50,4,-2,-2,2⟩] else
  if n == 7 then [⟨53,51,2,-1,3,-2⟩,⟨53,47,2,-1,-2,1⟩,⟨51,53,3,-2,2,-1⟩,⟨47,53,-2,1,2,-1⟩,⟨47,54,-2,1,-2,2⟩,⟨54,47,-2,2,-2,1⟩] else
  if n == 8 then [⟨50,58,-2,1,-2,2⟩,⟨58,50,-2,2,-2,1⟩] else
  if n == 9 then [⟨55,51,2,-1,3,-2⟩,⟨51,55,3,-2,2,-1⟩,⟨65,61,4,-1,5,-2⟩,⟨61,65,5,-2,4,-1⟩,⟨53,62,-2,1,-2,2⟩,⟨62,53,-2,2,-2,1⟩] else
  if n == 11 then [⟨59,70,-2,1,-2,2⟩,⟨70,59,-2,2,-2,1⟩] else
  if n == 12 then [⟨62,74,-2,1,-2,2⟩,⟨74,62,-2,2,-2,1⟩] else
  if n == 13 then [⟨65,78,-2,1,-2,2⟩,⟨78,65,-2,2,-2,1⟩] else
  if n == 14 then [⟨68,82,-2,1,-2,2⟩,⟨82,68,-2,2,-2,1⟩] else
  []

def holes6 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨73,59,-2,1,-2,2⟩,⟨59,73,-2,2,-2,1⟩] else
  if n == -13 then [⟨70,57,-2,1,-2,2⟩,⟨57,70,-2,2,-2,1⟩] else
  if n == -11 then [⟨64,53,-2,1,-2,2⟩,⟨53,64,-2,2,-2,1⟩] else
  if n == -10 then [⟨61,51,-2,1,-2,2⟩,⟨51,61,-2,2,-2,1⟩] else
  if n == -9 then [⟨61,67,0,2,1,2⟩,⟨76,82,1,1,2,1⟩,⟨67,61,1,2,0,2⟩,⟨67,58,1,2,-2,1⟩,⟨67,49,1,2,-2,2⟩,⟨67,88,1,2,0,-1⟩,⟨58,67,-2,1,1,2⟩,⟨58,49,-2,1,-2,2⟩,⟨49,67,-2,2,1,2⟩,⟨49,58,-2,2,-2,1⟩,⟨82,76,2,1,1,1⟩,⟨88,67,0,-1,1,2⟩] else
  if n == -8 then [⟨55,47,-2,1,-2,2⟩,⟨47,55,-2,2,-2,1⟩] else
  if n == -7 then [⟨52,45,-2,1,-2,2⟩,⟨45,52,-2,2,-2,1⟩] else
  if n == -5 then [⟨46,41,-2,1,-2,2⟩,⟨41,46,-2,2,-2,1⟩] else
  if n == -4 then [⟨41,47,-1,3,0,3⟩,⟨47,41,0,3,-1,3⟩,⟨47,43,0,3,-2,1⟩,⟨43,47,-2,1,0,3⟩,⟨43,39,-2,1,-2,2⟩,⟨39,43,-2,2,-2,1⟩] else
  if n == -1 then [⟨34,33,-2,1,-2,2⟩,⟨33,34,-2,2,-2,1⟩] else
  if n == 1 then [⟨34,35,-2,1,-2,2⟩,⟨35,34,-2,2,-2,1⟩] else
  if n == 5 then [⟨49,55,1,-2,2,-2⟩,⟨55,49,2,-2,1,-2⟩,⟨55,51,2,-2,-2,2⟩,⟨46,51,-2,1,-2,2⟩,⟨51,55,-2,2,2,-2⟩,⟨51,46,-2,2,-2,1⟩] else
  if n == 7 then [⟨55,61,2,-2,3,-2⟩,⟨55,59,2,-2,-2,2⟩,⟨61,55,3,-2,2,-2⟩,⟨52,59,-2,1,-2,2⟩,⟨59,55,-2,2,2,-2⟩,⟨59,52,-2,2,-2,1⟩] else
  if n == 11 then [⟨64,75,-2,1,-2,2⟩,⟨75,64,-2,2,-2,1⟩] else
  if n == 13 then [⟨70,83,-2,1,-2,2⟩,⟨83,70,-2,2,-2,1⟩] else
  []

def holes7 (n : Int) : List Matrix.Quad :=
  if n == -13 then [⟨75,62,-2,1,-2,2⟩,⟨62,75,-2,2,-2,1⟩] else
  if n == -12 then [⟨72,60,-2,1,-2,2⟩,⟨60,72,-2,2,-2,1⟩] else
  if n == -11 then [⟨69,58,-2,1,-2,2⟩,⟨58,69,-2,2,-2,1⟩] else
  if n == -10 then [⟨66,56,-2,1,-2,2⟩,⟨56,66,-2,2,-2,1⟩] else
  if n == -9 then [⟨63,54,-2,1,-2,2⟩,⟨54,63,-2,2,-2,1⟩] else
  if n == -8 then [⟨60,52,-2,1,-2,2⟩,⟨52,60,-2,2,-2,1⟩] else
  if n == -6 then [⟨54,48,-2,1,-2,2⟩,⟨48,54,-2,2,-2,1⟩] else
  if n == -5 then [⟨51,46,-2,1,-2,2⟩,⟨46,51,-2,2,-2,1⟩] else
  if n == -4 then [⟨48,44,-2,1,-2,2⟩,⟨44,48,-2,2,-2,1⟩] else
  if n == -3 then [⟨45,42,-2,1,-2,2⟩,⟨42,45,-2,2,-2,1⟩] else
  if n == -2 then [⟨42,40,-2,1,-2,2⟩,⟨40,42,-2,2,-2,1⟩] else
  if n == -1 then [⟨39,38,-2,1,-2,2⟩,⟨38,39,-2,2,-2,1⟩] else
  if n == 1 then [⟨39,40,-2,1,-2,2⟩,⟨40,39,-2,2,-2,1⟩] else
  if n == 2 then [⟨42,44,-2,1,-2,2⟩,⟨44,42,-2,2,-2,1⟩] else
  if n == 3 then [⟨45,48,-2,1,-2,2⟩,⟨48,45,-2,2,-2,1⟩] else
  if n == 4 then [⟨48,52,-2,1,-2,2⟩,⟨52,48,-2,2,-2,1⟩] else
  if n == 5 then [⟨51,56,-2,1,-2,2⟩,⟨56,51,-2,2,-2,1⟩] else
  if n == 6 then [⟨54,60,-2,1,-2,2⟩,⟨60,54,-2,2,-2,1⟩] else
  if n == 8 then [⟨60,68,-2,1,-2,2⟩,⟨68,60,-2,2,-2,1⟩] else
  if n == 9 then [⟨63,72,-2,1,-2,2⟩,⟨72,63,-2,2,-2,1⟩] else
  if n == 10 then [⟨66,76,-2,1,-2,2⟩,⟨76,66,-2,2,-2,1⟩] else
  if n == 11 then [⟨69,80,-2,1,-2,2⟩,⟨80,69,-2,2,-2,1⟩] else
  if n == 12 then [⟨72,84,-2,1,-2,2⟩,⟨84,72,-2,2,-2,1⟩] else
  if n == 13 then [⟨75,88,-2,1,-2,2⟩,⟨88,75,-2,2,-2,1⟩] else
  if n == 15 then [⟨81,96,-2,1,-2,2⟩,⟨96,81,-2,2,-2,1⟩] else
  []

def holes8 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨83,69,-2,1,-2,2⟩,⟨69,83,-2,2,-2,1⟩] else
  if n == -13 then [⟨80,67,-2,1,-2,2⟩,⟨67,80,-2,2,-2,1⟩] else
  if n == -12 then [⟨81,89,0,2,1,2⟩,⟨101,109,1,1,2,1⟩,⟨89,81,1,2,0,2⟩,⟨89,77,1,2,-2,1⟩,⟨89,65,1,2,-2,2⟩,⟨89,117,1,2,0,-1⟩,⟨77,89,-2,1,1,2⟩,⟨77,65,-2,1,-2,2⟩,⟨65,89,-2,2,1,2⟩,⟨65,77,-2,2,-2,1⟩,⟨109,101,2,1,1,1⟩,⟨117,89,0,-1,1,2⟩] else
  if n == -11 then [⟨74,63,-2,1,-2,2⟩,⟨63,74,-2,2,-2,1⟩] else
  if n == -10 then [⟨71,61,-2,1,-2,2⟩,⟨61,71,-2,2,-2,1⟩] else
  if n == -9 then [⟨68,59,-2,1,-2,2⟩,⟨59,68,-2,2,-2,1⟩] else
  if n == -7 then [⟨62,55,-2,1,-2,2⟩,⟨55,62,-2,2,-2,1⟩] else
  if n == -6 then [⟨59,53,-2,1,-2,2⟩,⟨53,59,-2,2,-2,1⟩] else
  if n == -5 then [⟨56,51,-2,1,-2,2⟩,⟨51,56,-2,2,-2,1⟩] else
  if n == -3 then [⟨50,47,-2,1,-2,2⟩,⟨47,50,-2,2,-2,1⟩] else
  if n == -2 then [⟨41,49,-2,4,-1,4⟩,⟨49,41,-1,4,-2,4⟩,⟨47,45,-2,1,-2,2⟩,⟨45,47,-2,2,-2,1⟩,⟨61,69,0,2,1,2⟩,⟨69,61,1,2,0,2⟩] else
  if n == -1 then [⟨44,43,-2,1,-2,2⟩,⟨43,44,-2,2,-2,1⟩] else
  if n == 1 then [⟨44,45,-2,1,-2,2⟩,⟨45,44,-2,2,-2,1⟩] else
  if n == 3 then [⟨50,53,-2,1,-2,2⟩,⟨53,50,-2,2,-2,1⟩] else
  if n == 5 then [⟨56,61,-2,1,-2,2⟩,⟨61,56,-2,2,-2,1⟩] else
  if n == 7 then [⟨62,69,-2,1,-2,2⟩,⟨69,62,-2,2,-2,1⟩] else
  if n == 9 then [⟨68,77,-2,1,-2,2⟩,⟨77,68,-2,2,-2,1⟩] else
  if n == 11 then [⟨74,85,-2,1,-2,2⟩,⟨85,74,-2,2,-2,1⟩] else
  if n == 13 then [⟨80,93,-2,1,-2,2⟩,⟨93,80,-2,2,-2,1⟩] else
  if n == 15 then [⟨86,101,-2,1,-2,2⟩,⟨101,86,-2,2,-2,1⟩] else
  []

def holes (d n : Int) : List Matrix.Quad :=
  if d == 1 then holes1 n else
  if d == 2 then holes2 n else
  if d == 3 then holes3 n else
  if d == 4 then holes4 n else
  if d == 5 then holes5 n else
  if d == 6 then holes6 n else
  if d == 7 then holes7 n else
  if d == 8 then holes8 n else
  []

end Second.P63
end

-- SecondTierP63Test1Part0
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int), panel.test holes 1 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Test1Part1
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part1 : ∀ n ∈ ([10, 11, 12, 13, 14, 15] : List Int), panel.test holes 1 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Board02
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part1 : ∀ n ∈ ([8, 9, 10, 11, 12, 13, 14, 15] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Board03
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part1 : ∀ n ∈ ([7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Board04
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part1 : ∀ n ∈ ([-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Board05
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part1 : ∀ n ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part2 : ∀ n ∈ ([9, 10, 11, 12, 13, 14, 15] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Board06
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part1 : ∀ n ∈ ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part2 : ∀ n ∈ ([7, 8, 9, 10, 11, 12, 13] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part3 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Board07
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part0 : ∀ n ∈ ([-14, -13, -12, -11, -10] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part1 : ∀ n ∈ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part2 : ∀ n ∈ ([3, 4, 5, 6, 7, 8, 9, 10] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part3 : ∀ n ∈ ([11, 12, 13, 14, 15] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Board08
section
namespace Second.P63

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part0 : ∀ n ∈ ([-14, -13, -12] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part1 : ∀ n ∈ ([-11, -10, -9, -8, -7, -6] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part2 : ∀ n ∈ ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part3 : ∀ n ∈ ([6, 7, 8, 9, 10, 11] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part4 : ∀ n ∈ ([12, 13, 14, 15] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

end Second.P63
end

-- SecondTierP63Result
section
namespace Second.P63
open AP.Panel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem all_rows : ∀ d ∈ dens, ∀ n ∈ nums, panel.test holes d n = true ∨ panel.halfTest holes d n = true := by
  intro d hd
  simp only [dens,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact .inl (row1part0 n mem)
    · exact .inl (row1part1 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] ++ [8, 9, 10, 11, 12, 13, 14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact .inr (row2part0 n mem)
    · exact .inr (row2part1 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] ++ [7, 8, 9, 10, 11, 12, 13, 14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact .inr (row3part0 n mem)
    · exact .inr (row3part1 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5, -4, -3, -2] ++ [-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem
    · exact .inr (row4part0 n mem)
    · exact .inr (row4part1 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7, -6, -5] ++ ([-4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] ++ ([9, 10, 11, 12, 13, 14, 15]))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem
    · exact .inr (row5part0 n mem)
    · exact .inr (row5part1 n mem)
    · exact .inr (row5part2 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9] ++ ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6] ++ ([7, 8, 9, 10, 11, 12, 13] ++ ([14, 15])))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem
    · exact .inr (row6part0 n mem)
    · exact .inr (row6part1 n mem)
    · exact .inr (row6part2 n mem)
    · exact .inr (row6part3 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10] ++ ([-9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2] ++ ([3, 4, 5, 6, 7, 8, 9, 10] ++ ([11, 12, 13, 14, 15])))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem
    · exact .inr (row7part0 n mem)
    · exact .inr (row7part1 n mem)
    · exact .inr (row7part2 n mem)
    · exact .inr (row7part3 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12] ++ ([-11, -10, -9, -8, -7, -6] ++ ([-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5] ++ ([6, 7, 8, 9, 10, 11] ++ ([12, 13, 14, 15]))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem
    · exact .inr (row8part0 n mem)
    · exact .inr (row8part1 n mem)
    · exact .inr (row8part2 n mem)
    · exact .inr (row8part3 n mem)
    · exact .inr (row8part4 n mem)

theorem closed : Refuted (Charts.plane[63]?.getD []) := by
  have eq : Charts.plane[63]?.getD [] = panel.pts.map lift := by decide +kernel
  rw [eq]
  exact sound (holes := holes) valid all_rows

end Second.P63
end

-- SecondTierP63Leaf
section
namespace Second.P63
open Charts

theorem smaller (p58 : Refuted (plane[58]?.getD [])) (p60 : Refuted (plane[60]?.getD [])) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 :=
  P61.smaller p58 p60 closed

end Second.P63
end

-- SecondTierP60Panel
section
namespace Second.P60
open AP

def panel : Panel := ⟨[(0, 0), (1, 0), (0, 1), (-2, 2), (0, 2), (-1, 0)],
  [(-1, 0), (0, -1), (1, 0), (1, -2), (2, 0), (0, 1), (-2, 0), (-1, 2)],
  [(2, -2), (0, -2), (1, -1), (3, -2), (-1, 1), (2, -1), (1, 1), (-2, 2), (-3, 2), (-2, 1), (0, 2), (1, 2), (-1, -1), (-1, -2)],
  (0, 0), (0, 1), (0, 2), [(1, 0), (-2, 2), (-1, 0)]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
theorem valid : panel.table := by
  unfold Panel.table
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes1 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨48,79,-2,1,1,-1⟩,⟨49,35,-1,1,-1,2⟩,⟨49,51,-1,1,1,1⟩,⟨35,49,-1,2,-1,1⟩,⟨35,78,-1,2,0,-1⟩,⟨78,35,0,-1,-1,2⟩,⟨79,48,1,-1,-2,1⟩,⟨51,49,1,1,-1,1⟩] else
  if n == -13 then [⟨45,74,-2,1,1,-1⟩,⟨46,33,-1,1,-1,2⟩,⟨46,48,-1,1,1,1⟩,⟨33,46,-1,2,-1,1⟩,⟨33,73,-1,2,0,-1⟩,⟨73,33,0,-1,-1,2⟩,⟨74,45,1,-1,-2,1⟩,⟨48,46,1,1,-1,1⟩] else
  if n == -12 then [⟨42,69,-2,1,1,-1⟩,⟨43,31,-1,1,-1,2⟩,⟨43,45,-1,1,1,1⟩,⟨31,43,-1,2,-1,1⟩,⟨31,68,-1,2,0,-1⟩,⟨68,31,0,-1,-1,2⟩,⟨69,42,1,-1,-2,1⟩,⟨45,43,1,1,-1,1⟩] else
  if n == -11 then [⟨39,64,-2,1,1,-1⟩,⟨40,29,-1,1,-1,2⟩,⟨40,42,-1,1,1,1⟩,⟨29,40,-1,2,-1,1⟩,⟨29,63,-1,2,0,-1⟩,⟨63,29,0,-1,-1,2⟩,⟨64,39,1,-1,-2,1⟩,⟨42,40,1,1,-1,1⟩] else
  if n == -10 then [⟨36,59,-2,1,1,-1⟩,⟨37,27,-1,1,-1,2⟩,⟨37,39,-1,1,1,1⟩,⟨27,37,-1,2,-1,1⟩,⟨27,58,-1,2,0,-1⟩,⟨58,27,0,-1,-1,2⟩,⟨59,36,1,-1,-2,1⟩,⟨39,37,1,1,-1,1⟩] else
  if n == -9 then [⟨33,54,-2,1,1,-1⟩,⟨34,25,-1,1,-1,2⟩,⟨34,36,-1,1,1,1⟩,⟨25,34,-1,2,-1,1⟩,⟨25,53,-1,2,0,-1⟩,⟨53,25,0,-1,-1,2⟩,⟨54,33,1,-1,-2,1⟩,⟨36,34,1,1,-1,1⟩] else
  if n == -8 then [⟨30,49,-2,1,1,-1⟩,⟨31,23,-1,1,-1,2⟩,⟨31,33,-1,1,1,1⟩,⟨23,31,-1,2,-1,1⟩,⟨23,48,-1,2,0,-1⟩,⟨48,23,0,-1,-1,2⟩,⟨49,30,1,-1,-2,1⟩,⟨33,31,1,1,-1,1⟩] else
  if n == -7 then [⟨27,44,-2,1,1,-1⟩,⟨28,21,-1,1,-1,2⟩,⟨28,30,-1,1,1,1⟩,⟨21,28,-1,2,-1,1⟩,⟨21,43,-1,2,0,-1⟩,⟨43,21,0,-1,-1,2⟩,⟨44,27,1,-1,-2,1⟩,⟨30,28,1,1,-1,1⟩] else
  if n == -6 then [⟨24,39,-2,1,1,-1⟩,⟨25,19,-1,1,-1,2⟩,⟨25,27,-1,1,1,1⟩,⟨19,25,-1,2,-1,1⟩,⟨19,38,-1,2,0,-1⟩,⟨38,19,0,-1,-1,2⟩,⟨39,24,1,-1,-2,1⟩,⟨27,25,1,1,-1,1⟩] else
  if n == -5 then [⟨25,20,2,1,2,2⟩,⟨25,22,2,1,-1,1⟩,⟨20,25,2,2,2,1⟩,⟨21,34,-2,1,1,-1⟩,⟨22,25,-1,1,2,1⟩,⟨22,17,-1,1,-1,2⟩,⟨22,24,-1,1,1,1⟩,⟨17,22,-1,2,-1,1⟩,⟨17,33,-1,2,0,-1⟩,⟨33,17,0,-1,-1,2⟩,⟨34,21,1,-1,-2,1⟩,⟨24,22,1,1,-1,1⟩] else
  if n == -4 then [⟨12,21,0,3,1,1⟩,⟨21,12,1,1,0,3⟩,⟨21,17,1,1,1,2⟩,⟨21,18,1,1,2,2⟩,⟨21,19,1,1,-1,1⟩,⟨21,15,1,1,-1,2⟩,⟨17,21,1,2,1,1⟩,⟨17,26,1,2,2,0⟩,⟨17,22,1,2,2,1⟩,⟨13,27,1,3,3,0⟩,⟨30,18,2,-1,2,2⟩,⟨26,17,2,0,1,2⟩,⟨22,17,2,1,1,2⟩,⟨22,18,2,1,2,2⟩,⟨22,19,2,1,-1,1⟩,⟨22,15,2,1,-1,2⟩,⟨18,21,2,2,1,1⟩,⟨18,30,2,2,2,-1⟩,⟨18,22,2,2,2,1⟩,⟨18,27,2,2,3,0⟩,⟨18,19,2,2,-1,1⟩,⟨18,15,2,2,-1,2⟩,⟨18,29,2,2,1,-1⟩,⟨27,13,3,0,1,3⟩,⟨27,18,3,0,2,2⟩,⟨19,21,-1,1,1,1⟩,⟨19,22,-1,1,2,1⟩,⟨19,18,-1,1,2,2⟩,⟨19,15,-1,1,-1,2⟩,⟨15,21,-1,2,1,1⟩,⟨15,22,-1,2,2,1⟩,⟨15,18,-1,2,2,2⟩,⟨15,19,-1,2,-1,1⟩,⟨15,28,-1,2,0,-1⟩,⟨28,15,0,-1,-1,2⟩,⟨29,18,1,-1,2,2⟩] else
  if n == 5 then [⟨24,21,1,1,3,0⟩,⟨24,22,1,1,-1,1⟩,⟨24,27,1,1,-1,2⟩,⟨29,20,1,2,2,0⟩,⟨15,27,2,-1,-1,2⟩,⟨20,29,2,0,1,2⟩,⟨20,25,2,0,2,1⟩,⟨20,21,2,0,3,0⟩,⟨25,20,2,1,2,0⟩,⟨25,21,2,1,3,0⟩,⟨25,22,2,1,-1,1⟩,⟨16,21,3,-1,3,0⟩,⟨21,24,3,0,1,1⟩,⟨21,20,3,0,2,0⟩,⟨21,25,3,0,2,1⟩,⟨21,16,3,0,3,-1⟩,⟨21,22,3,0,-1,1⟩,⟨21,27,3,0,-1,2⟩,⟨21,14,3,0,1,-1⟩,⟨22,24,-1,1,1,1⟩,⟨22,25,-1,1,2,1⟩,⟨22,21,-1,1,3,0⟩,⟨22,27,-1,1,-1,2⟩,⟨27,24,-1,2,1,1⟩,⟨27,15,-1,2,2,-1⟩,⟨27,21,-1,2,3,0⟩,⟨27,22,-1,2,-1,1⟩,⟨27,13,-1,2,0,-1⟩,⟨13,27,0,-1,-1,2⟩,⟨14,21,1,-1,3,0⟩] else
  if n == 6 then [⟨28,25,2,1,-1,1⟩,⟨24,15,-2,1,1,-1⟩,⟨25,28,-1,1,2,1⟩,⟨25,31,-1,1,-1,2⟩,⟨25,27,-1,1,1,1⟩,⟨31,25,-1,2,-1,1⟩,⟨31,14,-1,2,0,-1⟩,⟨14,31,0,-1,-1,2⟩,⟨15,24,1,-1,-2,1⟩,⟨27,25,1,1,-1,1⟩] else
  if n == 7 then [⟨27,16,-2,1,1,-1⟩,⟨28,35,-1,1,-1,2⟩,⟨28,30,-1,1,1,1⟩,⟨35,28,-1,2,-1,1⟩,⟨35,15,-1,2,0,-1⟩,⟨15,35,0,-1,-1,2⟩,⟨16,27,1,-1,-2,1⟩,⟨30,28,1,1,-1,1⟩] else
  if n == 8 then [⟨30,17,-2,1,1,-1⟩,⟨31,39,-1,1,-1,2⟩,⟨31,33,-1,1,1,1⟩,⟨39,31,-1,2,-1,1⟩,⟨39,16,-1,2,0,-1⟩,⟨16,39,0,-1,-1,2⟩,⟨17,30,1,-1,-2,1⟩,⟨33,31,1,1,-1,1⟩] else
  if n == 9 then [⟨33,18,-2,1,1,-1⟩,⟨34,43,-1,1,-1,2⟩,⟨34,36,-1,1,1,1⟩,⟨43,34,-1,2,-1,1⟩,⟨43,17,-1,2,0,-1⟩,⟨17,43,0,-1,-1,2⟩,⟨18,33,1,-1,-2,1⟩,⟨36,34,1,1,-1,1⟩] else
  if n == 10 then [⟨36,19,-2,1,1,-1⟩,⟨37,47,-1,1,-1,2⟩,⟨37,39,-1,1,1,1⟩,⟨47,37,-1,2,-1,1⟩,⟨47,18,-1,2,0,-1⟩,⟨18,47,0,-1,-1,2⟩,⟨19,36,1,-1,-2,1⟩,⟨39,37,1,1,-1,1⟩] else
  if n == 11 then [⟨39,20,-2,1,1,-1⟩,⟨40,51,-1,1,-1,2⟩,⟨40,42,-1,1,1,1⟩,⟨51,40,-1,2,-1,1⟩,⟨51,19,-1,2,0,-1⟩,⟨19,51,0,-1,-1,2⟩,⟨20,39,1,-1,-2,1⟩,⟨42,40,1,1,-1,1⟩] else
  if n == 12 then [⟨42,21,-2,1,1,-1⟩,⟨43,55,-1,1,-1,2⟩,⟨43,45,-1,1,1,1⟩,⟨55,43,-1,2,-1,1⟩,⟨55,20,-1,2,0,-1⟩,⟨20,55,0,-1,-1,2⟩,⟨21,42,1,-1,-2,1⟩,⟨45,43,1,1,-1,1⟩] else
  if n == 13 then [⟨45,22,-2,1,1,-1⟩,⟨46,59,-1,1,-1,2⟩,⟨46,48,-1,1,1,1⟩,⟨59,46,-1,2,-1,1⟩,⟨59,21,-1,2,0,-1⟩,⟨21,59,0,-1,-1,2⟩,⟨22,45,1,-1,-2,1⟩,⟨48,46,1,1,-1,1⟩] else
  if n == 14 then [⟨48,23,-2,1,1,-1⟩,⟨49,63,-1,1,-1,2⟩,⟨49,51,-1,1,1,1⟩,⟨63,49,-1,2,-1,1⟩,⟨63,22,-1,2,0,-1⟩,⟨22,63,0,-1,-1,2⟩,⟨23,48,1,-1,-2,1⟩,⟨51,49,1,1,-1,1⟩] else
  if n == 15 then [⟨51,24,-2,1,1,-1⟩,⟨52,67,-1,1,-1,2⟩,⟨52,54,-1,1,1,1⟩,⟨67,52,-1,2,-1,1⟩,⟨67,23,-1,2,0,-1⟩,⟨23,67,0,-1,-1,2⟩,⟨24,51,1,-1,-2,1⟩,⟨54,52,1,1,-1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes2 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨53,87,-2,1,1,-1⟩,⟨55,41,-1,1,-1,2⟩,⟨55,59,-1,1,1,1⟩,⟨41,55,-1,2,-1,1⟩,⟨41,85,-1,2,0,-1⟩,⟨85,41,0,-1,-1,2⟩,⟨87,53,1,-1,-2,1⟩,⟨59,55,1,1,-1,1⟩] else
  if n == -13 then [⟨50,82,-2,1,1,-1⟩,⟨52,39,-1,1,-1,2⟩,⟨52,56,-1,1,1,1⟩,⟨39,52,-1,2,-1,1⟩,⟨39,80,-1,2,0,-1⟩,⟨80,39,0,-1,-1,2⟩,⟨82,50,1,-1,-2,1⟩,⟨56,52,1,1,-1,1⟩] else
  if n == -12 then [⟨47,77,-2,1,1,-1⟩,⟨49,37,-1,1,-1,2⟩,⟨49,53,-1,1,1,1⟩,⟨37,49,-1,2,-1,1⟩,⟨37,75,-1,2,0,-1⟩,⟨75,37,0,-1,-1,2⟩,⟨77,47,1,-1,-2,1⟩,⟨53,49,1,1,-1,1⟩] else
  if n == -11 then [⟨44,72,-2,1,1,-1⟩,⟨46,35,-1,1,-1,2⟩,⟨46,50,-1,1,1,1⟩,⟨35,46,-1,2,-1,1⟩,⟨35,70,-1,2,0,-1⟩,⟨70,35,0,-1,-1,2⟩,⟨72,44,1,-1,-2,1⟩,⟨50,46,1,1,-1,1⟩] else
  if n == -10 then [⟨49,39,2,1,2,2⟩,⟨49,43,2,1,-1,1⟩,⟨39,49,2,2,2,1⟩,⟨41,67,-2,1,1,-1⟩,⟨43,49,-1,1,2,1⟩,⟨43,33,-1,1,-1,2⟩,⟨43,47,-1,1,1,1⟩,⟨33,43,-1,2,-1,1⟩,⟨33,65,-1,2,0,-1⟩,⟨65,33,0,-1,-1,2⟩,⟨67,41,1,-1,-2,1⟩,⟨47,43,1,1,-1,1⟩] else
  if n == -9 then [⟨38,62,-2,1,1,-1⟩,⟨40,31,-1,1,-1,2⟩,⟨40,44,-1,1,1,1⟩,⟨31,40,-1,2,-1,1⟩,⟨31,60,-1,2,0,-1⟩,⟨60,31,0,-1,-1,2⟩,⟨62,38,1,-1,-2,1⟩,⟨44,40,1,1,-1,1⟩] else
  if n == -8 then [⟨23,41,0,3,1,1⟩,⟨41,23,1,1,0,3⟩,⟨41,33,1,1,1,2⟩,⟨41,35,1,1,2,2⟩,⟨41,37,1,1,-1,1⟩,⟨41,29,1,1,-1,2⟩,⟨33,41,1,2,1,1⟩,⟨33,51,1,2,2,0⟩,⟨33,43,1,2,2,1⟩,⟨25,53,1,3,3,0⟩,⟨59,35,2,-1,2,2⟩,⟨51,33,2,0,1,2⟩,⟨43,33,2,1,1,2⟩,⟨43,35,2,1,2,2⟩,⟨43,37,2,1,-1,1⟩,⟨43,29,2,1,-1,2⟩,⟨35,41,2,2,1,1⟩,⟨35,59,2,2,2,-1⟩,⟨35,43,2,2,2,1⟩,⟨35,53,2,2,3,0⟩,⟨35,37,2,2,-1,1⟩,⟨35,29,2,2,-1,2⟩,⟨35,57,2,2,1,-1⟩,⟨53,25,3,0,1,3⟩,⟨53,35,3,0,2,2⟩,⟨37,41,-1,1,1,1⟩,⟨37,43,-1,1,2,1⟩,⟨37,35,-1,1,2,2⟩,⟨37,29,-1,1,-1,2⟩,⟨29,41,-1,2,1,1⟩,⟨29,43,-1,2,2,1⟩,⟨29,35,-1,2,2,2⟩,⟨29,37,-1,2,-1,1⟩,⟨29,55,-1,2,0,-1⟩,⟨55,29,0,-1,-1,2⟩,⟨57,35,1,-1,2,2⟩] else
  if n == -7 then [⟨32,52,-2,1,1,-1⟩,⟨34,27,-1,1,-1,2⟩,⟨34,38,-1,1,1,1⟩,⟨27,34,-1,2,-1,1⟩,⟨27,50,-1,2,0,-1⟩,⟨50,27,0,-1,-1,2⟩,⟨52,32,1,-1,-2,1⟩,⟨38,34,1,1,-1,1⟩] else
  if n == -5 then [⟨26,42,-2,1,1,-1⟩,⟨28,23,-1,1,-1,2⟩,⟨28,32,-1,1,1,1⟩,⟨23,28,-1,2,-1,1⟩,⟨23,40,-1,2,0,-1⟩,⟨40,23,0,-1,-1,2⟩,⟨42,26,1,-1,-2,1⟩,⟨32,28,1,1,-1,1⟩] else
  if n == 7 then [⟨32,24,-2,1,1,-1⟩,⟨34,41,-1,1,-1,2⟩,⟨34,38,-1,1,1,1⟩,⟨41,34,-1,2,-1,1⟩,⟨41,22,-1,2,0,-1⟩,⟨22,41,0,-1,-1,2⟩,⟨24,32,1,-1,-2,1⟩,⟨38,34,1,1,-1,1⟩] else
  if n == 9 then [⟨38,26,-2,1,1,-1⟩,⟨40,49,-1,1,-1,2⟩,⟨40,44,-1,1,1,1⟩,⟨49,40,-1,2,-1,1⟩,⟨49,24,-1,2,0,-1⟩,⟨24,49,0,-1,-1,2⟩,⟨26,38,1,-1,-2,1⟩,⟨44,40,1,1,-1,1⟩] else
  if n == 10 then [⟨47,41,1,1,3,0⟩,⟨47,43,1,1,-1,1⟩,⟨47,53,1,1,-1,2⟩,⟨57,39,1,2,2,0⟩,⟨29,53,2,-1,-1,2⟩,⟨39,57,2,0,1,2⟩,⟨39,49,2,0,2,1⟩,⟨39,41,2,0,3,0⟩,⟨49,39,2,1,2,0⟩,⟨49,41,2,1,3,0⟩,⟨49,43,2,1,-1,1⟩,⟨31,41,3,-1,3,0⟩,⟨41,47,3,0,1,1⟩,⟨41,39,3,0,2,0⟩,⟨41,49,3,0,2,1⟩,⟨41,31,3,0,3,-1⟩,⟨41,43,3,0,-1,1⟩,⟨41,53,3,0,-1,2⟩,⟨41,27,3,0,1,-1⟩,⟨43,47,-1,1,1,1⟩,⟨43,49,-1,1,2,1⟩,⟨43,41,-1,1,3,0⟩,⟨43,53,-1,1,-1,2⟩,⟨53,47,-1,2,1,1⟩,⟨53,29,-1,2,2,-1⟩,⟨53,41,-1,2,3,0⟩,⟨53,43,-1,2,-1,1⟩,⟨53,25,-1,2,0,-1⟩,⟨25,53,0,-1,-1,2⟩,⟨27,41,1,-1,3,0⟩] else
  if n == 11 then [⟨44,28,-2,1,1,-1⟩,⟨46,57,-1,1,-1,2⟩,⟨46,50,-1,1,1,1⟩,⟨57,46,-1,2,-1,1⟩,⟨57,26,-1,2,0,-1⟩,⟨26,57,0,-1,-1,2⟩,⟨28,44,1,-1,-2,1⟩,⟨50,46,1,1,-1,1⟩] else
  if n == 12 then [⟨55,49,2,1,-1,1⟩,⟨47,29,-2,1,1,-1⟩,⟨49,55,-1,1,2,1⟩,⟨49,61,-1,1,-1,2⟩,⟨49,53,-1,1,1,1⟩,⟨61,49,-1,2,-1,1⟩,⟨61,27,-1,2,0,-1⟩,⟨27,61,0,-1,-1,2⟩,⟨29,47,1,-1,-2,1⟩,⟨53,49,1,1,-1,1⟩] else
  if n == 13 then [⟨50,30,-2,1,1,-1⟩,⟨52,65,-1,1,-1,2⟩,⟨52,56,-1,1,1,1⟩,⟨65,52,-1,2,-1,1⟩,⟨65,28,-1,2,0,-1⟩,⟨28,65,0,-1,-1,2⟩,⟨30,50,1,-1,-2,1⟩,⟨56,52,1,1,-1,1⟩] else
  if n == 14 then [⟨53,31,-2,1,1,-1⟩,⟨55,69,-1,1,-1,2⟩,⟨55,59,-1,1,1,1⟩,⟨69,55,-1,2,-1,1⟩,⟨69,29,-1,2,0,-1⟩,⟨29,69,0,-1,-1,2⟩,⟨31,53,1,-1,-2,1⟩,⟨59,55,1,1,-1,1⟩] else
  if n == 15 then [⟨56,32,-2,1,1,-1⟩,⟨58,73,-1,1,-1,2⟩,⟨58,62,-1,1,1,1⟩,⟨73,58,-1,2,-1,1⟩,⟨73,30,-1,2,0,-1⟩,⟨30,73,0,-1,-1,2⟩,⟨32,56,1,-1,-2,1⟩,⟨62,58,1,1,-1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes3 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨58,95,-2,1,1,-1⟩,⟨61,47,-1,1,-1,2⟩,⟨61,67,-1,1,1,1⟩,⟨47,61,-1,2,-1,1⟩,⟨47,92,-1,2,0,-1⟩,⟨92,47,0,-1,-1,2⟩,⟨95,58,1,-1,-2,1⟩,⟨67,61,1,1,-1,1⟩] else
  if n == -13 then [⟨55,90,-2,1,1,-1⟩,⟨58,45,-1,1,-1,2⟩,⟨58,64,-1,1,1,1⟩,⟨45,58,-1,2,-1,1⟩,⟨45,87,-1,2,0,-1⟩,⟨87,45,0,-1,-1,2⟩,⟨90,55,1,-1,-2,1⟩,⟨64,58,1,1,-1,1⟩] else
  if n == -12 then [⟨34,61,0,3,1,1⟩,⟨61,34,1,1,0,3⟩,⟨61,49,1,1,1,2⟩,⟨61,52,1,1,2,2⟩,⟨61,55,1,1,-1,1⟩,⟨61,43,1,1,-1,2⟩,⟨49,61,1,2,1,1⟩,⟨49,76,1,2,2,0⟩,⟨49,64,1,2,2,1⟩,⟨37,79,1,3,3,0⟩,⟨88,52,2,-1,2,2⟩,⟨76,49,2,0,1,2⟩,⟨64,49,2,1,1,2⟩,⟨64,52,2,1,2,2⟩,⟨64,55,2,1,-1,1⟩,⟨64,43,2,1,-1,2⟩,⟨52,61,2,2,1,1⟩,⟨52,88,2,2,2,-1⟩,⟨52,64,2,2,2,1⟩,⟨52,79,2,2,3,0⟩,⟨52,55,2,2,-1,1⟩,⟨52,43,2,2,-1,2⟩,⟨52,85,2,2,1,-1⟩,⟨79,37,3,0,1,3⟩,⟨79,52,3,0,2,2⟩,⟨55,61,-1,1,1,1⟩,⟨55,64,-1,1,2,1⟩,⟨55,52,-1,1,2,2⟩,⟨55,43,-1,1,-1,2⟩,⟨43,61,-1,2,1,1⟩,⟨43,64,-1,2,2,1⟩,⟨43,52,-1,2,2,2⟩,⟨43,55,-1,2,-1,1⟩,⟨43,82,-1,2,0,-1⟩,⟨82,43,0,-1,-1,2⟩,⟨85,52,1,-1,2,2⟩] else
  if n == -11 then [⟨49,80,-2,1,1,-1⟩,⟨52,41,-1,1,-1,2⟩,⟨52,58,-1,1,1,1⟩,⟨41,52,-1,2,-1,1⟩,⟨41,77,-1,2,0,-1⟩,⟨77,41,0,-1,-1,2⟩,⟨80,49,1,-1,-2,1⟩,⟨58,52,1,1,-1,1⟩] else
  if n == -10 then [⟨46,75,-2,1,1,-1⟩,⟨49,39,-1,1,-1,2⟩,⟨49,55,-1,1,1,1⟩,⟨39,49,-1,2,-1,1⟩,⟨39,72,-1,2,0,-1⟩,⟨72,39,0,-1,-1,2⟩,⟨75,46,1,-1,-2,1⟩,⟨55,49,1,1,-1,1⟩] else
  if n == -8 then [⟨40,65,-2,1,1,-1⟩,⟨43,35,-1,1,-1,2⟩,⟨43,49,-1,1,1,1⟩,⟨35,43,-1,2,-1,1⟩,⟨35,62,-1,2,0,-1⟩,⟨62,35,0,-1,-1,2⟩,⟨65,40,1,-1,-2,1⟩,⟨49,43,1,1,-1,1⟩] else
  if n == -7 then [⟨37,60,-2,1,1,-1⟩,⟨40,33,-1,1,-1,2⟩,⟨40,46,-1,1,1,1⟩,⟨33,40,-1,2,-1,1⟩,⟨33,57,-1,2,0,-1⟩,⟨57,33,0,-1,-1,2⟩,⟨60,37,1,-1,-2,1⟩,⟨46,40,1,1,-1,1⟩] else
  if n == -5 then [⟨31,50,-2,1,1,-1⟩,⟨34,29,-1,1,-1,2⟩,⟨34,40,-1,1,1,1⟩,⟨29,34,-1,2,-1,1⟩,⟨29,47,-1,2,0,-1⟩,⟨47,29,0,-1,-1,2⟩,⟨50,31,1,-1,-2,1⟩,⟨40,34,1,1,-1,1⟩] else
  if n == -4 then [⟨28,45,-2,1,1,-1⟩,⟨31,27,-1,1,-1,2⟩,⟨31,37,-1,1,1,1⟩,⟨27,31,-1,2,-1,1⟩,⟨27,42,-1,2,0,-1⟩,⟨42,27,0,-1,-1,2⟩,⟨45,28,1,-1,-2,1⟩,⟨37,31,1,1,-1,1⟩] else
  if n == 7 then [⟨37,32,-2,1,1,-1⟩,⟨40,47,-1,1,-1,2⟩,⟨40,46,-1,1,1,1⟩,⟨47,40,-1,2,-1,1⟩,⟨47,29,-1,2,0,-1⟩,⟨29,47,0,-1,-1,2⟩,⟨32,37,1,-1,-2,1⟩,⟨46,40,1,1,-1,1⟩] else
  if n == 8 then [⟨40,33,-2,1,1,-1⟩,⟨43,51,-1,1,-1,2⟩,⟨43,49,-1,1,1,1⟩,⟨51,43,-1,2,-1,1⟩,⟨51,30,-1,2,0,-1⟩,⟨30,51,0,-1,-1,2⟩,⟨33,40,1,-1,-2,1⟩,⟨49,43,1,1,-1,1⟩] else
  if n == 10 then [⟨46,35,-2,1,1,-1⟩,⟨49,59,-1,1,-1,2⟩,⟨49,55,-1,1,1,1⟩,⟨59,49,-1,2,-1,1⟩,⟨59,32,-1,2,0,-1⟩,⟨32,59,0,-1,-1,2⟩,⟨35,46,1,-1,-2,1⟩,⟨55,49,1,1,-1,1⟩] else
  if n == 11 then [⟨49,36,-2,1,1,-1⟩,⟨52,63,-1,1,-1,2⟩,⟨52,58,-1,1,1,1⟩,⟨63,52,-1,2,-1,1⟩,⟨63,33,-1,2,0,-1⟩,⟨33,63,0,-1,-1,2⟩,⟨36,49,1,-1,-2,1⟩,⟨58,52,1,1,-1,1⟩] else
  if n == 13 then [⟨55,38,-2,1,1,-1⟩,⟨58,71,-1,1,-1,2⟩,⟨58,64,-1,1,1,1⟩,⟨71,58,-1,2,-1,1⟩,⟨71,35,-1,2,0,-1⟩,⟨35,71,0,-1,-1,2⟩,⟨38,55,1,-1,-2,1⟩,⟨64,58,1,1,-1,1⟩] else
  if n == 14 then [⟨58,39,-2,1,1,-1⟩,⟨61,75,-1,1,-1,2⟩,⟨61,67,-1,1,1,1⟩,⟨75,61,-1,2,-1,1⟩,⟨75,36,-1,2,0,-1⟩,⟨36,75,0,-1,-1,2⟩,⟨39,58,1,-1,-2,1⟩,⟨67,61,1,1,-1,1⟩] else
  if n == 15 then [⟨70,61,1,1,3,0⟩,⟨70,64,1,1,-1,1⟩,⟨70,79,1,1,-1,2⟩,⟨85,58,1,2,2,0⟩,⟨43,79,2,-1,-1,2⟩,⟨58,85,2,0,1,2⟩,⟨58,73,2,0,2,1⟩,⟨58,61,2,0,3,0⟩,⟨73,58,2,1,2,0⟩,⟨73,61,2,1,3,0⟩,⟨73,64,2,1,-1,1⟩,⟨46,61,3,-1,3,0⟩,⟨61,70,3,0,1,1⟩,⟨61,58,3,0,2,0⟩,⟨61,73,3,0,2,1⟩,⟨61,46,3,0,3,-1⟩,⟨61,64,3,0,-1,1⟩,⟨61,79,3,0,-1,2⟩,⟨61,40,3,0,1,-1⟩,⟨64,70,-1,1,1,1⟩,⟨64,73,-1,1,2,1⟩,⟨64,61,-1,1,3,0⟩,⟨64,79,-1,1,-1,2⟩,⟨79,70,-1,2,1,1⟩,⟨79,43,-1,2,2,-1⟩,⟨79,61,-1,2,3,0⟩,⟨79,64,-1,2,-1,1⟩,⟨79,37,-1,2,0,-1⟩,⟨37,79,0,-1,-1,2⟩,⟨40,61,1,-1,3,0⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes4 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨63,103,-2,1,1,-1⟩,⟨67,53,-1,1,-1,2⟩,⟨67,75,-1,1,1,1⟩,⟨53,67,-1,2,-1,1⟩,⟨53,99,-1,2,0,-1⟩,⟨99,53,0,-1,-1,2⟩,⟨103,63,1,-1,-2,1⟩,⟨75,67,1,1,-1,1⟩] else
  if n == -13 then [⟨60,98,-2,1,1,-1⟩,⟨64,51,-1,1,-1,2⟩,⟨64,72,-1,1,1,1⟩,⟨51,64,-1,2,-1,1⟩,⟨51,94,-1,2,0,-1⟩,⟨94,51,0,-1,-1,2⟩,⟨98,60,1,-1,-2,1⟩,⟨72,64,1,1,-1,1⟩] else
  if n == -11 then [⟨54,88,-2,1,1,-1⟩,⟨58,47,-1,1,-1,2⟩,⟨58,66,-1,1,1,1⟩,⟨47,58,-1,2,-1,1⟩,⟨47,84,-1,2,0,-1⟩,⟨84,47,0,-1,-1,2⟩,⟨88,54,1,-1,-2,1⟩,⟨66,58,1,1,-1,1⟩] else
  if n == -10 then [⟨51,83,-2,1,1,-1⟩,⟨55,45,-1,1,-1,2⟩,⟨55,63,-1,1,1,1⟩,⟨45,55,-1,2,-1,1⟩,⟨45,79,-1,2,0,-1⟩,⟨79,45,0,-1,-1,2⟩,⟨83,51,1,-1,-2,1⟩,⟨63,55,1,1,-1,1⟩] else
  if n == -9 then [⟨48,78,-2,1,1,-1⟩,⟨52,43,-1,1,-1,2⟩,⟨52,60,-1,1,1,1⟩,⟨43,52,-1,2,-1,1⟩,⟨43,74,-1,2,0,-1⟩,⟨74,43,0,-1,-1,2⟩,⟨78,48,1,-1,-2,1⟩,⟨60,52,1,1,-1,1⟩] else
  if n == -7 then [⟨42,68,-2,1,1,-1⟩,⟨46,39,-1,1,-1,2⟩,⟨46,54,-1,1,1,1⟩,⟨39,46,-1,2,-1,1⟩,⟨39,64,-1,2,0,-1⟩,⟨64,39,0,-1,-1,2⟩,⟨68,42,1,-1,-2,1⟩,⟨54,46,1,1,-1,1⟩] else
  if n == -5 then [⟨36,58,-2,1,1,-1⟩,⟨40,35,-1,1,-1,2⟩,⟨40,48,-1,1,1,1⟩,⟨35,40,-1,2,-1,1⟩,⟨35,54,-1,2,0,-1⟩,⟨54,35,0,-1,-1,2⟩,⟨58,36,1,-1,-2,1⟩,⟨48,40,1,1,-1,1⟩] else
  if n == -3 then [⟨29,33,0,4,1,4⟩,⟨39,43,1,2,2,2⟩,⟨33,29,1,4,0,4⟩,⟨30,48,-2,1,1,-1⟩,⟨43,39,2,2,1,2⟩,⟨34,31,-1,1,-1,2⟩,⟨34,42,-1,1,1,1⟩,⟨31,34,-1,2,-1,1⟩,⟨31,44,-1,2,0,-1⟩,⟨44,31,0,-1,-1,2⟩,⟨48,30,1,-1,-2,1⟩,⟨42,34,1,1,-1,1⟩] else
  if n == 7 then [⟨51,55,2,0,3,0⟩,⟨41,45,3,-2,4,-2⟩,⟨55,51,3,0,2,0⟩,⟨45,41,4,-2,3,-2⟩,⟨42,40,-2,1,1,-1⟩,⟨46,53,-1,1,-1,2⟩,⟨46,54,-1,1,1,1⟩,⟨53,46,-1,2,-1,1⟩,⟨53,36,-1,2,0,-1⟩,⟨36,53,0,-1,-1,2⟩,⟨40,42,1,-1,-2,1⟩,⟨54,46,1,1,-1,1⟩] else
  if n == 9 then [⟨48,42,-2,1,1,-1⟩,⟨52,61,-1,1,-1,2⟩,⟨52,60,-1,1,1,1⟩,⟨61,52,-1,2,-1,1⟩,⟨61,38,-1,2,0,-1⟩,⟨38,61,0,-1,-1,2⟩,⟨42,48,1,-1,-2,1⟩,⟨60,52,1,1,-1,1⟩] else
  if n == 11 then [⟨54,44,-2,1,1,-1⟩,⟨58,69,-1,1,-1,2⟩,⟨58,66,-1,1,1,1⟩,⟨69,58,-1,2,-1,1⟩,⟨69,40,-1,2,0,-1⟩,⟨40,69,0,-1,-1,2⟩,⟨44,54,1,-1,-2,1⟩,⟨66,58,1,1,-1,1⟩] else
  if n == 13 then [⟨60,46,-2,1,1,-1⟩,⟨64,77,-1,1,-1,2⟩,⟨64,72,-1,1,1,1⟩,⟨77,64,-1,2,-1,1⟩,⟨77,42,-1,2,0,-1⟩,⟨42,77,0,-1,-1,2⟩,⟨46,60,1,-1,-2,1⟩,⟨72,64,1,1,-1,1⟩] else
  if n == 14 then [⟨63,47,-2,1,1,-1⟩,⟨67,81,-1,1,-1,2⟩,⟨67,75,-1,1,1,1⟩,⟨81,67,-1,2,-1,1⟩,⟨81,43,-1,2,0,-1⟩,⟨43,81,0,-1,-1,2⟩,⟨47,63,1,-1,-2,1⟩,⟨75,67,1,1,-1,1⟩] else
  if n == 15 then [⟨66,48,-2,1,1,-1⟩,⟨70,85,-1,1,-1,2⟩,⟨70,78,-1,1,1,1⟩,⟨85,70,-1,2,-1,1⟩,⟨85,44,-1,2,0,-1⟩,⟨44,85,0,-1,-1,2⟩,⟨48,66,1,-1,-2,1⟩,⟨78,70,1,1,-1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes5 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨68,111,-2,1,1,-1⟩,⟨73,59,-1,1,-1,2⟩,⟨73,83,-1,1,1,1⟩,⟨59,73,-1,2,-1,1⟩,⟨59,106,-1,2,0,-1⟩,⟨106,59,0,-1,-1,2⟩,⟨111,68,1,-1,-2,1⟩,⟨83,73,1,1,-1,1⟩] else
  if n == -13 then [⟨65,106,-2,1,1,-1⟩,⟨70,57,-1,1,-1,2⟩,⟨70,80,-1,1,1,1⟩,⟨57,70,-1,2,-1,1⟩,⟨57,101,-1,2,0,-1⟩,⟨101,57,0,-1,-1,2⟩,⟨106,65,1,-1,-2,1⟩,⟨80,70,1,1,-1,1⟩] else
  if n == -12 then [⟨62,101,-2,1,1,-1⟩,⟨67,55,-1,1,-1,2⟩,⟨67,77,-1,1,1,1⟩,⟨55,67,-1,2,-1,1⟩,⟨55,96,-1,2,0,-1⟩,⟨96,55,0,-1,-1,2⟩,⟨101,62,1,-1,-2,1⟩,⟨77,67,1,1,-1,1⟩] else
  if n == -11 then [⟨59,96,-2,1,1,-1⟩,⟨64,53,-1,1,-1,2⟩,⟨64,74,-1,1,1,1⟩,⟨53,64,-1,2,-1,1⟩,⟨53,91,-1,2,0,-1⟩,⟨91,53,0,-1,-1,2⟩,⟨96,59,1,-1,-2,1⟩,⟨74,64,1,1,-1,1⟩] else
  if n == -9 then [⟨53,86,-2,1,1,-1⟩,⟨58,49,-1,1,-1,2⟩,⟨58,68,-1,1,1,1⟩,⟨49,58,-1,2,-1,1⟩,⟨49,81,-1,2,0,-1⟩,⟨81,49,0,-1,-1,2⟩,⟨86,53,1,-1,-2,1⟩,⟨68,58,1,1,-1,1⟩] else
  if n == -8 then [⟨50,81,-2,1,1,-1⟩,⟨55,47,-1,1,-1,2⟩,⟨55,65,-1,1,1,1⟩,⟨47,55,-1,2,-1,1⟩,⟨47,76,-1,2,0,-1⟩,⟨76,47,0,-1,-1,2⟩,⟨81,50,1,-1,-2,1⟩,⟨65,55,1,1,-1,1⟩] else
  if n == -7 then [⟨47,76,-2,1,1,-1⟩,⟨52,45,-1,1,-1,2⟩,⟨52,62,-1,1,1,1⟩,⟨45,52,-1,2,-1,1⟩,⟨45,71,-1,2,0,-1⟩,⟨71,45,0,-1,-1,2⟩,⟨76,47,1,-1,-2,1⟩,⟨62,52,1,1,-1,1⟩] else
  if n == -6 then [⟨44,71,-2,1,1,-1⟩,⟨49,43,-1,1,-1,2⟩,⟨49,59,-1,1,1,1⟩,⟨43,49,-1,2,-1,1⟩,⟨43,66,-1,2,0,-1⟩,⟨66,43,0,-1,-1,2⟩,⟨71,44,1,-1,-2,1⟩,⟨59,49,1,1,-1,1⟩] else
  if n == -4 then [⟨38,61,-2,1,1,-1⟩,⟨43,39,-1,1,-1,2⟩,⟨43,53,-1,1,1,1⟩,⟨39,43,-1,2,-1,1⟩,⟨39,56,-1,2,0,-1⟩,⟨56,39,0,-1,-1,2⟩,⟨61,38,1,-1,-2,1⟩,⟨53,43,1,1,-1,1⟩] else
  if n == -3 then [⟨35,56,-2,1,1,-1⟩,⟨40,37,-1,1,-1,2⟩,⟨40,50,-1,1,1,1⟩,⟨37,40,-1,2,-1,1⟩,⟨37,51,-1,2,0,-1⟩,⟨51,37,0,-1,-1,2⟩,⟨56,35,1,-1,-2,1⟩,⟨50,40,1,1,-1,1⟩] else
  if n == -2 then [⟨32,51,-2,1,1,-1⟩,⟨37,35,-1,1,-1,2⟩,⟨37,47,-1,1,1,1⟩,⟨35,37,-1,2,-1,1⟩,⟨35,46,-1,2,0,-1⟩,⟨46,35,0,-1,-1,2⟩,⟨51,32,1,-1,-2,1⟩,⟨47,37,1,1,-1,1⟩] else
  if n == -1 then [⟨29,46,-2,1,1,-1⟩,⟨34,33,-1,1,-1,2⟩,⟨34,44,-1,1,1,1⟩,⟨33,34,-1,2,-1,1⟩,⟨33,41,-1,2,1,4⟩,⟨41,33,1,4,-1,2⟩,⟨46,29,1,-1,-2,1⟩,⟨44,34,1,1,-1,1⟩] else
  if n == 1 then [⟨29,42,-2,1,1,-1⟩,⟨31,41,-1,-2,1,-2⟩,⟨32,37,-1,-1,0,-1⟩,⟨34,35,-1,1,-1,2⟩,⟨34,36,-1,1,0,-2⟩,⟨34,44,-1,1,1,1⟩,⟨35,34,-1,2,-1,1⟩,⟨35,36,-1,2,0,-2⟩,⟨35,37,-1,2,0,-1⟩,⟨35,41,-1,2,1,-2⟩,⟨36,34,0,-2,-1,1⟩,⟨36,35,0,-2,-1,2⟩,⟨36,37,0,-2,0,-1⟩,⟨37,32,0,-1,-1,-1⟩,⟨37,35,0,-1,-1,2⟩,⟨37,36,0,-1,0,-2⟩,⟨41,31,1,-2,-1,-2⟩,⟨41,35,1,-2,-1,2⟩,⟨42,29,1,-1,-2,1⟩,⟨44,34,1,1,-1,1⟩] else
  if n == 2 then [⟨33,43,-1,-1,1,-1⟩,⟨32,43,-2,1,1,-1⟩,⟨36,46,0,-2,2,-2⟩,⟨36,50,0,-2,2,0⟩,⟨38,39,0,-1,-1,2⟩,⟨38,41,0,-1,1,-2⟩,⟨37,39,-1,1,-1,2⟩,⟨37,41,-1,1,1,-2⟩,⟨37,43,-1,1,1,-1⟩,⟨37,47,-1,1,1,1⟩,⟨39,38,-1,2,0,-1⟩,⟨39,37,-1,2,-1,1⟩,⟨39,41,-1,2,1,-2⟩,⟨39,43,-1,2,1,-1⟩,⟨41,38,1,-2,0,-1⟩,⟨41,37,1,-2,-1,1⟩,⟨41,39,1,-2,-1,2⟩,⟨43,33,1,-1,-1,-1⟩,⟨43,32,1,-1,-2,1⟩,⟨43,37,1,-1,-1,1⟩,⟨43,39,1,-1,-1,2⟩,⟨46,36,2,-2,0,-2⟩,⟨47,37,1,1,-1,1⟩,⟨50,36,2,0,0,-2⟩] else
  if n == 3 then [⟨39,43,0,-1,-1,2⟩,⟨39,46,0,-1,2,-2⟩,⟨35,44,-2,1,1,-1⟩,⟨41,44,1,-2,1,-1⟩,⟨41,43,1,-2,-1,2⟩,⟨41,51,1,-2,3,-2⟩,⟨41,52,1,-2,2,0⟩,⟨44,35,1,-1,-2,1⟩,⟨44,41,1,-1,1,-2⟩,⟨44,43,1,-1,-1,2⟩,⟨40,43,-1,1,-1,2⟩,⟨40,46,-1,1,2,-2⟩,⟨40,50,-1,1,1,1⟩,⟨43,39,-1,2,0,-1⟩,⟨43,41,-1,2,1,-2⟩,⟨43,44,-1,2,1,-1⟩,⟨43,40,-1,2,-1,1⟩,⟨43,46,-1,2,2,-2⟩,⟨43,49,-1,2,2,-1⟩,⟨46,39,2,-2,0,-1⟩,⟨46,40,2,-2,-1,1⟩,⟨46,43,2,-2,-1,2⟩,⟨49,43,2,-1,-1,2⟩,⟨51,41,3,-2,1,-2⟩,⟨50,40,1,1,-1,1⟩,⟨52,41,2,0,1,-2⟩] else
  if n == 4 then [⟨40,47,0,-1,-1,2⟩,⟨41,46,1,-2,2,-2⟩,⟨45,38,1,-1,-2,1⟩,⟨45,43,1,-1,-1,1⟩,⟨45,47,1,-1,-1,2⟩,⟨38,45,-2,1,1,-1⟩,⟨46,41,2,-2,1,-2⟩,⟨46,50,2,-2,2,-1⟩,⟨46,54,2,-2,2,0⟩,⟨50,46,2,-1,2,-2⟩,⟨50,47,2,-1,-1,2⟩,⟨43,45,-1,1,1,-1⟩,⟨43,47,-1,1,-1,2⟩,⟨43,53,-1,1,1,1⟩,⟨47,40,-1,2,0,-1⟩,⟨47,45,-1,2,1,-1⟩,⟨47,50,-1,2,2,-1⟩,⟨47,43,-1,2,-1,1⟩,⟨47,51,-1,2,3,-2⟩,⟨51,47,3,-2,-1,2⟩,⟨53,43,1,1,-1,1⟩,⟨54,46,2,0,2,-2⟩] else
  if n == 6 then [⟨47,44,1,-1,-2,1⟩,⟨44,47,-2,1,1,-1⟩,⟨49,55,-1,1,-1,2⟩,⟨49,59,-1,1,1,1⟩,⟨55,49,-1,2,-1,1⟩,⟨55,42,-1,2,0,-1⟩,⟨42,55,0,-1,-1,2⟩,⟨59,49,1,1,-1,1⟩] else
  if n == 7 then [⟨47,48,-2,1,1,-1⟩,⟨52,59,-1,1,-1,2⟩,⟨52,62,-1,1,1,1⟩,⟨59,52,-1,2,-1,1⟩,⟨59,43,-1,2,0,-1⟩,⟨43,59,0,-1,-1,2⟩,⟨48,47,1,-1,-2,1⟩,⟨62,52,1,1,-1,1⟩] else
  if n == 8 then [⟨50,49,-2,1,1,-1⟩,⟨55,63,-1,1,-1,2⟩,⟨55,65,-1,1,1,1⟩,⟨63,55,-1,2,-1,1⟩,⟨63,44,-1,2,0,-1⟩,⟨44,63,0,-1,-1,2⟩,⟨49,50,1,-1,-2,1⟩,⟨65,55,1,1,-1,1⟩] else
  if n == 9 then [⟨53,50,-2,1,1,-1⟩,⟨58,67,-1,1,-1,2⟩,⟨58,68,-1,1,1,1⟩,⟨67,58,-1,2,-1,1⟩,⟨67,45,-1,2,0,-1⟩,⟨45,67,0,-1,-1,2⟩,⟨50,53,1,-1,-2,1⟩,⟨68,58,1,1,-1,1⟩] else
  if n == 11 then [⟨59,52,-2,1,1,-1⟩,⟨64,75,-1,1,-1,2⟩,⟨64,74,-1,1,1,1⟩,⟨75,64,-1,2,-1,1⟩,⟨75,47,-1,2,0,-1⟩,⟨47,75,0,-1,-1,2⟩,⟨52,59,1,-1,-2,1⟩,⟨74,64,1,1,-1,1⟩] else
  if n == 12 then [⟨62,53,-2,1,1,-1⟩,⟨67,79,-1,1,-1,2⟩,⟨67,77,-1,1,1,1⟩,⟨79,67,-1,2,-1,1⟩,⟨79,48,-1,2,0,-1⟩,⟨48,79,0,-1,-1,2⟩,⟨53,62,1,-1,-2,1⟩,⟨77,67,1,1,-1,1⟩] else
  if n == 13 then [⟨65,54,-2,1,1,-1⟩,⟨70,83,-1,1,-1,2⟩,⟨70,80,-1,1,1,1⟩,⟨83,70,-1,2,-1,1⟩,⟨83,49,-1,2,0,-1⟩,⟨49,83,0,-1,-1,2⟩,⟨54,65,1,-1,-2,1⟩,⟨80,70,1,1,-1,1⟩] else
  if n == 14 then [⟨68,55,-2,1,1,-1⟩,⟨73,87,-1,1,-1,2⟩,⟨73,83,-1,1,1,1⟩,⟨87,73,-1,2,-1,1⟩,⟨87,50,-1,2,0,-1⟩,⟨50,87,0,-1,-1,2⟩,⟨55,68,1,-1,-2,1⟩,⟨83,73,1,1,-1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes6 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨73,119,-2,1,1,-1⟩,⟨79,65,-1,1,-1,2⟩,⟨79,91,-1,1,1,1⟩,⟨65,79,-1,2,-1,1⟩,⟨65,113,-1,2,0,-1⟩,⟨113,65,0,-1,-1,2⟩,⟨119,73,1,-1,-2,1⟩,⟨91,79,1,1,-1,1⟩] else
  if n == -13 then [⟨70,114,-2,1,1,-1⟩,⟨76,63,-1,1,-1,2⟩,⟨76,88,-1,1,1,1⟩,⟨63,76,-1,2,-1,1⟩,⟨63,108,-1,2,0,-1⟩,⟨108,63,0,-1,-1,2⟩,⟨114,70,1,-1,-2,1⟩,⟨88,76,1,1,-1,1⟩] else
  if n == -11 then [⟨64,104,-2,1,1,-1⟩,⟨70,59,-1,1,-1,2⟩,⟨70,82,-1,1,1,1⟩,⟨59,70,-1,2,-1,1⟩,⟨59,98,-1,2,0,-1⟩,⟨98,59,0,-1,-1,2⟩,⟨104,64,1,-1,-2,1⟩,⟨82,70,1,1,-1,1⟩] else
  if n == -10 then [⟨61,99,-2,1,1,-1⟩,⟨67,57,-1,1,-1,2⟩,⟨67,79,-1,1,1,1⟩,⟨57,67,-1,2,-1,1⟩,⟨57,93,-1,2,0,-1⟩,⟨93,57,0,-1,-1,2⟩,⟨99,61,1,-1,-2,1⟩,⟨79,67,1,1,-1,1⟩] else
  if n == -8 then [⟨55,89,-2,1,1,-1⟩,⟨61,53,-1,1,-1,2⟩,⟨61,73,-1,1,1,1⟩,⟨53,61,-1,2,-1,1⟩,⟨53,83,-1,2,0,-1⟩,⟨83,53,0,-1,-1,2⟩,⟨89,55,1,-1,-2,1⟩,⟨73,61,1,1,-1,1⟩] else
  if n == -7 then [⟨52,84,-2,1,1,-1⟩,⟨58,51,-1,1,-1,2⟩,⟨58,70,-1,1,1,1⟩,⟨51,58,-1,2,-1,1⟩,⟨51,78,-1,2,0,-1⟩,⟨78,51,0,-1,-1,2⟩,⟨84,52,1,-1,-2,1⟩,⟨70,58,1,1,-1,1⟩] else
  if n == -5 then [⟨46,74,-2,1,1,-1⟩,⟨52,47,-1,1,-1,2⟩,⟨52,64,-1,1,1,1⟩,⟨47,52,-1,2,-1,1⟩,⟨47,68,-1,2,0,-1⟩,⟨68,47,0,-1,-1,2⟩,⟨74,46,1,-1,-2,1⟩,⟨64,52,1,1,-1,1⟩] else
  if n == -1 then [⟨34,54,-2,1,1,-1⟩,⟨40,39,-1,1,-1,2⟩,⟨40,52,-1,1,1,1⟩,⟨39,40,-1,2,-1,1⟩,⟨39,48,-1,2,0,-1⟩,⟨48,39,0,-1,-1,2⟩,⟨54,34,1,-1,-2,1⟩,⟨52,40,1,1,-1,1⟩] else
  if n == 1 then [⟨34,50,-2,1,1,-1⟩,⟨40,41,-1,1,-1,2⟩,⟨40,52,-1,1,1,1⟩,⟨41,40,-1,2,-1,1⟩,⟨41,44,-1,2,0,-1⟩,⟨44,41,0,-1,-1,2⟩,⟨50,34,1,-1,-2,1⟩,⟨52,40,1,1,-1,1⟩] else
  if n == 5 then [⟨46,54,-2,1,1,-1⟩,⟨52,57,-1,1,-1,2⟩,⟨52,64,-1,1,1,1⟩,⟨57,52,-1,2,-1,1⟩,⟨57,48,-1,2,0,-1⟩,⟨48,57,0,-1,-1,2⟩,⟨54,46,1,-1,-2,1⟩,⟨64,52,1,1,-1,1⟩] else
  if n == 7 then [⟨52,56,-2,1,1,-1⟩,⟨58,65,-1,1,-1,2⟩,⟨58,70,-1,1,1,1⟩,⟨65,58,-1,2,-1,1⟩,⟨65,50,-1,2,0,-1⟩,⟨50,65,0,-1,-1,2⟩,⟨56,52,1,-1,-2,1⟩,⟨70,58,1,1,-1,1⟩] else
  if n == 11 then [⟨64,60,-2,1,1,-1⟩,⟨70,81,-1,1,-1,2⟩,⟨70,82,-1,1,1,1⟩,⟨81,70,-1,2,-1,1⟩,⟨81,54,-1,2,0,-1⟩,⟨54,81,0,-1,-1,2⟩,⟨60,64,1,-1,-2,1⟩,⟨82,70,1,1,-1,1⟩] else
  if n == 13 then [⟨70,62,-2,1,1,-1⟩,⟨76,89,-1,1,-1,2⟩,⟨76,88,-1,1,1,1⟩,⟨89,76,-1,2,-1,1⟩,⟨89,56,-1,2,0,-1⟩,⟨56,89,0,-1,-1,2⟩,⟨62,70,1,-1,-2,1⟩,⟨88,76,1,1,-1,1⟩] else
  if n == 14 then [⟨73,63,-2,1,1,-1⟩,⟨79,93,-1,1,-1,2⟩,⟨79,91,-1,1,1,1⟩,⟨93,79,-1,2,-1,1⟩,⟨93,57,-1,2,0,-1⟩,⟨57,93,0,-1,-1,2⟩,⟨63,73,1,-1,-2,1⟩,⟨91,79,1,1,-1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes7 (n : Int) : List Matrix.Quad :=
  if n == -13 then [⟨75,122,-2,1,1,-1⟩,⟨82,69,-1,1,-1,2⟩,⟨82,96,-1,1,1,1⟩,⟨69,82,-1,2,-1,1⟩,⟨69,115,-1,2,0,-1⟩,⟨115,69,0,-1,-1,2⟩,⟨122,75,1,-1,-2,1⟩,⟨96,82,1,1,-1,1⟩] else
  if n == -12 then [⟨72,117,-2,1,1,-1⟩,⟨79,67,-1,1,-1,2⟩,⟨79,93,-1,1,1,1⟩,⟨67,79,-1,2,-1,1⟩,⟨67,110,-1,2,0,-1⟩,⟨110,67,0,-1,-1,2⟩,⟨117,72,1,-1,-2,1⟩,⟨93,79,1,1,-1,1⟩] else
  if n == -11 then [⟨69,112,-2,1,1,-1⟩,⟨76,65,-1,1,-1,2⟩,⟨76,90,-1,1,1,1⟩,⟨65,76,-1,2,-1,1⟩,⟨65,105,-1,2,0,-1⟩,⟨105,65,0,-1,-1,2⟩,⟨112,69,1,-1,-2,1⟩,⟨90,76,1,1,-1,1⟩] else
  if n == -10 then [⟨66,107,-2,1,1,-1⟩,⟨73,63,-1,1,-1,2⟩,⟨73,87,-1,1,1,1⟩,⟨63,73,-1,2,-1,1⟩,⟨63,100,-1,2,0,-1⟩,⟨100,63,0,-1,-1,2⟩,⟨107,66,1,-1,-2,1⟩,⟨87,73,1,1,-1,1⟩] else
  if n == -9 then [⟨63,102,-2,1,1,-1⟩,⟨70,61,-1,1,-1,2⟩,⟨70,84,-1,1,1,1⟩,⟨61,70,-1,2,-1,1⟩,⟨61,95,-1,2,0,-1⟩,⟨95,61,0,-1,-1,2⟩,⟨102,63,1,-1,-2,1⟩,⟨84,70,1,1,-1,1⟩] else
  if n == -8 then [⟨60,97,-2,1,1,-1⟩,⟨67,59,-1,1,-1,2⟩,⟨67,81,-1,1,1,1⟩,⟨59,67,-1,2,-1,1⟩,⟨59,90,-1,2,0,-1⟩,⟨90,59,0,-1,-1,2⟩,⟨97,60,1,-1,-2,1⟩,⟨81,67,1,1,-1,1⟩] else
  if n == -6 then [⟨54,87,-2,1,1,-1⟩,⟨61,55,-1,1,-1,2⟩,⟨61,75,-1,1,1,1⟩,⟨55,61,-1,2,-1,1⟩,⟨55,80,-1,2,0,-1⟩,⟨80,55,0,-1,-1,2⟩,⟨87,54,1,-1,-2,1⟩,⟨75,61,1,1,-1,1⟩] else
  if n == -5 then [⟨51,82,-2,1,1,-1⟩,⟨58,53,-1,1,-1,2⟩,⟨58,72,-1,1,1,1⟩,⟨53,58,-1,2,-1,1⟩,⟨53,75,-1,2,0,-1⟩,⟨75,53,0,-1,-1,2⟩,⟨82,51,1,-1,-2,1⟩,⟨72,58,1,1,-1,1⟩] else
  if n == -4 then [⟨48,77,-2,1,1,-1⟩,⟨55,51,-1,1,-1,2⟩,⟨55,69,-1,1,1,1⟩,⟨51,55,-1,2,-1,1⟩,⟨51,70,-1,2,0,-1⟩,⟨70,51,0,-1,-1,2⟩,⟨77,48,1,-1,-2,1⟩,⟨69,55,1,1,-1,1⟩] else
  if n == -3 then [⟨45,72,-2,1,1,-1⟩,⟨52,49,-1,1,-1,2⟩,⟨52,66,-1,1,1,1⟩,⟨49,52,-1,2,-1,1⟩,⟨49,65,-1,2,0,-1⟩,⟨65,49,0,-1,-1,2⟩,⟨72,45,1,-1,-2,1⟩,⟨66,52,1,1,-1,1⟩] else
  if n == -2 then [⟨42,67,-2,1,1,-1⟩,⟨49,47,-1,1,-1,2⟩,⟨49,63,-1,1,1,1⟩,⟨47,49,-1,2,-1,1⟩,⟨47,60,-1,2,0,-1⟩,⟨60,47,0,-1,-1,2⟩,⟨67,42,1,-1,-2,1⟩,⟨63,49,1,1,-1,1⟩] else
  if n == -1 then [⟨39,62,-2,1,1,-1⟩,⟨46,45,-1,1,-1,2⟩,⟨46,60,-1,1,1,1⟩,⟨45,46,-1,2,-1,1⟩,⟨45,55,-1,2,0,-1⟩,⟨55,45,0,-1,-1,2⟩,⟨62,39,1,-1,-2,1⟩,⟨60,46,1,1,-1,1⟩] else
  if n == 1 then [⟨39,58,-2,1,1,-1⟩,⟨46,47,-1,1,-1,2⟩,⟨46,60,-1,1,1,1⟩,⟨47,46,-1,2,-1,1⟩,⟨47,51,-1,2,0,-1⟩,⟨51,47,0,-1,-1,2⟩,⟨58,39,1,-1,-2,1⟩,⟨60,46,1,1,-1,1⟩] else
  if n == 2 then [⟨42,59,-2,1,1,-1⟩,⟨49,51,-1,1,-1,2⟩,⟨49,63,-1,1,1,1⟩,⟨51,49,-1,2,-1,1⟩,⟨51,52,-1,2,0,-1⟩,⟨52,51,0,-1,-1,2⟩,⟨59,42,1,-1,-2,1⟩,⟨63,49,1,1,-1,1⟩] else
  if n == 3 then [⟨45,60,-2,1,1,-1⟩,⟨52,55,-1,1,-1,2⟩,⟨52,66,-1,1,1,1⟩,⟨55,52,-1,2,-1,1⟩,⟨55,53,-1,2,0,-1⟩,⟨53,55,0,-1,-1,2⟩,⟨60,45,1,-1,-2,1⟩,⟨66,52,1,1,-1,1⟩] else
  if n == 4 then [⟨48,61,-2,1,1,-1⟩,⟨55,59,-1,1,-1,2⟩,⟨55,69,-1,1,1,1⟩,⟨59,55,-1,2,-1,1⟩,⟨59,54,-1,2,0,-1⟩,⟨54,59,0,-1,-1,2⟩,⟨61,48,1,-1,-2,1⟩,⟨69,55,1,1,-1,1⟩] else
  if n == 5 then [⟨51,62,-2,1,1,-1⟩,⟨58,63,-1,1,-1,2⟩,⟨58,72,-1,1,1,1⟩,⟨63,58,-1,2,-1,1⟩,⟨63,55,-1,2,0,-1⟩,⟨55,63,0,-1,-1,2⟩,⟨62,51,1,-1,-2,1⟩,⟨72,58,1,1,-1,1⟩] else
  if n == 6 then [⟨54,63,-2,1,1,-1⟩,⟨61,67,-1,1,-1,2⟩,⟨61,75,-1,1,1,1⟩,⟨67,61,-1,2,-1,1⟩,⟨67,56,-1,2,0,-1⟩,⟨56,67,0,-1,-1,2⟩,⟨63,54,1,-1,-2,1⟩,⟨75,61,1,1,-1,1⟩] else
  if n == 8 then [⟨60,65,-2,1,1,-1⟩,⟨67,75,-1,1,-1,2⟩,⟨67,81,-1,1,1,1⟩,⟨75,67,-1,2,-1,1⟩,⟨75,58,-1,2,0,-1⟩,⟨58,75,0,-1,-1,2⟩,⟨65,60,1,-1,-2,1⟩,⟨81,67,1,1,-1,1⟩] else
  if n == 9 then [⟨63,66,-2,1,1,-1⟩,⟨70,79,-1,1,-1,2⟩,⟨70,84,-1,1,1,1⟩,⟨79,70,-1,2,-1,1⟩,⟨79,59,-1,2,0,-1⟩,⟨59,79,0,-1,-1,2⟩,⟨66,63,1,-1,-2,1⟩,⟨84,70,1,1,-1,1⟩] else
  if n == 10 then [⟨66,67,-2,1,1,-1⟩,⟨73,83,-1,1,-1,2⟩,⟨73,87,-1,1,1,1⟩,⟨83,73,-1,2,-1,1⟩,⟨83,60,-1,2,0,-1⟩,⟨60,83,0,-1,-1,2⟩,⟨67,66,1,-1,-2,1⟩,⟨87,73,1,1,-1,1⟩] else
  if n == 11 then [⟨69,68,-2,1,1,-1⟩,⟨76,87,-1,1,-1,2⟩,⟨76,90,-1,1,1,1⟩,⟨87,76,-1,2,-1,1⟩,⟨87,61,-1,2,0,-1⟩,⟨61,87,0,-1,-1,2⟩,⟨68,69,1,-1,-2,1⟩,⟨90,76,1,1,-1,1⟩] else
  if n == 12 then [⟨72,69,-2,1,1,-1⟩,⟨79,91,-1,1,-1,2⟩,⟨79,93,-1,1,1,1⟩,⟨91,79,-1,2,-1,1⟩,⟨91,62,-1,2,0,-1⟩,⟨62,91,0,-1,-1,2⟩,⟨69,72,1,-1,-2,1⟩,⟨93,79,1,1,-1,1⟩] else
  if n == 13 then [⟨75,70,-2,1,1,-1⟩,⟨82,95,-1,1,-1,2⟩,⟨82,96,-1,1,1,1⟩,⟨95,82,-1,2,-1,1⟩,⟨95,63,-1,2,0,-1⟩,⟨63,95,0,-1,-1,2⟩,⟨70,75,1,-1,-2,1⟩,⟨96,82,1,1,-1,1⟩] else
  if n == 15 then [⟨81,72,-2,1,1,-1⟩,⟨88,103,-1,1,-1,2⟩,⟨88,102,-1,1,1,1⟩,⟨103,88,-1,2,-1,1⟩,⟨103,65,-1,2,0,-1⟩,⟨65,103,0,-1,-1,2⟩,⟨72,81,1,-1,-2,1⟩,⟨102,88,1,1,-1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes8 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨83,135,-2,1,1,-1⟩,⟨91,77,-1,1,-1,2⟩,⟨91,107,-1,1,1,1⟩,⟨77,91,-1,2,-1,1⟩,⟨77,127,-1,2,0,-1⟩,⟨127,77,0,-1,-1,2⟩,⟨135,83,1,-1,-2,1⟩,⟨107,91,1,1,-1,1⟩] else
  if n == -13 then [⟨80,130,-2,1,1,-1⟩,⟨88,75,-1,1,-1,2⟩,⟨88,104,-1,1,1,1⟩,⟨75,88,-1,2,-1,1⟩,⟨75,122,-1,2,0,-1⟩,⟨122,75,0,-1,-1,2⟩,⟨130,80,1,-1,-2,1⟩,⟨104,88,1,1,-1,1⟩] else
  if n == -11 then [⟨74,120,-2,1,1,-1⟩,⟨82,71,-1,1,-1,2⟩,⟨82,98,-1,1,1,1⟩,⟨71,82,-1,2,-1,1⟩,⟨71,112,-1,2,0,-1⟩,⟨112,71,0,-1,-1,2⟩,⟨120,74,1,-1,-2,1⟩,⟨98,82,1,1,-1,1⟩] else
  if n == -10 then [⟨71,115,-2,1,1,-1⟩,⟨79,69,-1,1,-1,2⟩,⟨79,95,-1,1,1,1⟩,⟨69,79,-1,2,-1,1⟩,⟨69,107,-1,2,0,-1⟩,⟨107,69,0,-1,-1,2⟩,⟨115,71,1,-1,-2,1⟩,⟨95,79,1,1,-1,1⟩] else
  if n == -9 then [⟨68,110,-2,1,1,-1⟩,⟨76,67,-1,1,-1,2⟩,⟨76,92,-1,1,1,1⟩,⟨67,76,-1,2,-1,1⟩,⟨67,102,-1,2,0,-1⟩,⟨102,67,0,-1,-1,2⟩,⟨110,68,1,-1,-2,1⟩,⟨92,76,1,1,-1,1⟩] else
  if n == -7 then [⟨62,100,-2,1,1,-1⟩,⟨70,63,-1,1,-1,2⟩,⟨70,86,-1,1,1,1⟩,⟨63,70,-1,2,-1,1⟩,⟨63,92,-1,2,0,-1⟩,⟨92,63,0,-1,-1,2⟩,⟨100,62,1,-1,-2,1⟩,⟨86,70,1,1,-1,1⟩] else
  if n == -6 then [⟨57,65,0,4,1,4⟩,⟨77,85,1,2,2,2⟩,⟨65,57,1,4,0,4⟩,⟨59,95,-2,1,1,-1⟩,⟨85,77,2,2,1,2⟩,⟨67,61,-1,1,-1,2⟩,⟨67,83,-1,1,1,1⟩,⟨61,67,-1,2,-1,1⟩,⟨61,87,-1,2,0,-1⟩,⟨87,61,0,-1,-1,2⟩,⟨95,59,1,-1,-2,1⟩,⟨83,67,1,1,-1,1⟩] else
  if n == -5 then [⟨56,90,-2,1,1,-1⟩,⟨64,59,-1,1,-1,2⟩,⟨64,80,-1,1,1,1⟩,⟨59,64,-1,2,-1,1⟩,⟨59,82,-1,2,0,-1⟩,⟨82,59,0,-1,-1,2⟩,⟨90,56,1,-1,-2,1⟩,⟨80,64,1,1,-1,1⟩] else
  if n == -3 then [⟨50,80,-2,1,1,-1⟩,⟨58,55,-1,1,-1,2⟩,⟨58,74,-1,1,1,1⟩,⟨55,58,-1,2,-1,1⟩,⟨55,72,-1,2,0,-1⟩,⟨72,55,0,-1,-1,2⟩,⟨80,50,1,-1,-2,1⟩,⟨74,58,1,1,-1,1⟩] else
  if n == -1 then [⟨44,70,-2,1,1,-1⟩,⟨52,51,-1,1,-1,2⟩,⟨52,68,-1,1,1,1⟩,⟨51,52,-1,2,-1,1⟩,⟨51,62,-1,2,0,-1⟩,⟨62,51,0,-1,-1,2⟩,⟨70,44,1,-1,-2,1⟩,⟨68,52,1,1,-1,1⟩] else
  if n == 1 then [⟨44,66,-2,1,1,-1⟩,⟨52,53,-1,1,-1,2⟩,⟨52,68,-1,1,1,1⟩,⟨53,52,-1,2,-1,1⟩,⟨53,58,-1,2,0,-1⟩,⟨58,53,0,-1,-1,2⟩,⟨66,44,1,-1,-2,1⟩,⟨68,52,1,1,-1,1⟩] else
  if n == 3 then [⟨50,68,-2,1,1,-1⟩,⟨58,61,-1,1,-1,2⟩,⟨58,74,-1,1,1,1⟩,⟨61,58,-1,2,-1,1⟩,⟨61,60,-1,2,0,-1⟩,⟨60,61,0,-1,-1,2⟩,⟨68,50,1,-1,-2,1⟩,⟨74,58,1,1,-1,1⟩] else
  if n == 5 then [⟨56,70,-2,1,1,-1⟩,⟨64,69,-1,1,-1,2⟩,⟨64,80,-1,1,1,1⟩,⟨69,64,-1,2,-1,1⟩,⟨69,62,-1,2,0,-1⟩,⟨62,69,0,-1,-1,2⟩,⟨70,56,1,-1,-2,1⟩,⟨80,64,1,1,-1,1⟩] else
  if n == 7 then [⟨62,72,-2,1,1,-1⟩,⟨70,77,-1,1,-1,2⟩,⟨70,86,-1,1,1,1⟩,⟨77,70,-1,2,-1,1⟩,⟨77,64,-1,2,0,-1⟩,⟨64,77,0,-1,-1,2⟩,⟨72,62,1,-1,-2,1⟩,⟨86,70,1,1,-1,1⟩] else
  if n == 9 then [⟨68,74,-2,1,1,-1⟩,⟨76,85,-1,1,-1,2⟩,⟨76,92,-1,1,1,1⟩,⟨85,76,-1,2,-1,1⟩,⟨85,66,-1,2,0,-1⟩,⟨66,85,0,-1,-1,2⟩,⟨74,68,1,-1,-2,1⟩,⟨92,76,1,1,-1,1⟩] else
  if n == 11 then [⟨74,76,-2,1,1,-1⟩,⟨82,93,-1,1,-1,2⟩,⟨82,98,-1,1,1,1⟩,⟨93,82,-1,2,-1,1⟩,⟨93,68,-1,2,0,-1⟩,⟨68,93,0,-1,-1,2⟩,⟨76,74,1,-1,-2,1⟩,⟨98,82,1,1,-1,1⟩] else
  if n == 13 then [⟨80,78,-2,1,1,-1⟩,⟨88,101,-1,1,-1,2⟩,⟨88,104,-1,1,1,1⟩,⟨101,88,-1,2,-1,1⟩,⟨101,70,-1,2,0,-1⟩,⟨70,101,0,-1,-1,2⟩,⟨78,80,1,-1,-2,1⟩,⟨104,88,1,1,-1,1⟩] else
  if n == 14 then [⟨101,109,2,0,3,0⟩,⟨81,89,3,-2,4,-2⟩,⟨109,101,3,0,2,0⟩,⟨89,81,4,-2,3,-2⟩,⟨83,79,-2,1,1,-1⟩,⟨91,105,-1,1,-1,2⟩,⟨91,107,-1,1,1,1⟩,⟨105,91,-1,2,-1,1⟩,⟨105,71,-1,2,0,-1⟩,⟨71,105,0,-1,-1,2⟩,⟨79,83,1,-1,-2,1⟩,⟨107,91,1,1,-1,1⟩] else
  if n == 15 then [⟨86,80,-2,1,1,-1⟩,⟨94,109,-1,1,-1,2⟩,⟨94,110,-1,1,1,1⟩,⟨109,94,-1,2,-1,1⟩,⟨109,72,-1,2,0,-1⟩,⟨72,109,0,-1,-1,2⟩,⟨80,86,1,-1,-2,1⟩,⟨110,94,1,1,-1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes (d n : Int) : List Matrix.Quad :=
  if d == 1 then holes1 n else
  if d == 2 then holes2 n else
  if d == 3 then holes3 n else
  if d == 4 then holes4 n else
  if d == 5 then holes5 n else
  if d == 6 then holes6 n else
  if d == 7 then holes7 n else
  if d == 8 then holes8 n else
  []

end Second.P60
end

-- SecondTierP60Board01
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part1 : ∀ n ∈ ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part2 : ∀ n ∈ ([5, 6, 7, 8, 9, 10] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part3 : ∀ n ∈ ([11, 12, 13, 14, 15] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Board02
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part1 : ∀ n ∈ ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part2 : ∀ n ∈ ([9, 10, 11, 12, 13] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part3 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Board03
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part0 : ∀ n ∈ ([-14, -13, -12, -11] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part1 : ∀ n ∈ ([-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part2 : ∀ n ∈ ([8, 9, 10, 11, 12, 13, 14, 15] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Board04
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part0 : ∀ n ∈ ([-14, -13, -12, -11, -10, -9, -8] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part1 : ∀ n ∈ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part2 : ∀ n ∈ ([9, 10, 11, 12, 13, 14, 15] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Board05
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part0 : ∀ n ∈ ([-14, -13, -12, -11, -10] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part1 : ∀ n ∈ ([-9, -8, -7, -6, -5, -4, -3, -2] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part2 : ∀ n ∈ ([-1, 0, 1, 2, 3] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part3 : ∀ n ∈ ([4, 5, 6, 7, 8, 9, 10] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part4 : ∀ n ∈ ([11, 12, 13, 14, 15] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Board06
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part0 : ∀ n ∈ ([-14, -13, -12, -11] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part1 : ∀ n ∈ ([-10, -9, -8, -7, -6, -5, -4, -3, -2] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part2 : ∀ n ∈ ([-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part3 : ∀ n ∈ ([10, 11, 12, 13, 14, 15] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Board07
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part0 : ∀ n ∈ ([-14, -13, -12, -11] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part1 : ∀ n ∈ ([-10, -9, -8, -7, -6] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part2 : ∀ n ∈ ([-5, -4, -3, -2, -1, 0, 1] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part3 : ∀ n ∈ ([2, 3, 4, 5, 6, 7] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part4 : ∀ n ∈ ([8, 9, 10, 11] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part5 : ∀ n ∈ ([12, 13, 14, 15] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Board08
section
namespace Second.P60

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part0 : ∀ n ∈ ([-14, -13, -12] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part1 : ∀ n ∈ ([-11, -10, -9, -8] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part2 : ∀ n ∈ ([-7, -6, -5, -4, -3, -2] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part3 : ∀ n ∈ ([-1, 0, 1, 2, 3, 4, 5, 6] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part4 : ∀ n ∈ ([7, 8, 9, 10] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part5 : ∀ n ∈ ([11, 12, 13] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part6 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

end Second.P60
end

-- SecondTierP60Result
section
namespace Second.P60
open AP.Panel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem all_rows : ∀ d ∈ dens, ∀ n ∈ nums, panel.test holes d n = true ∨ panel.halfTest holes d n = true := by
  intro d hd
  simp only [dens,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8, -7] ++ ([-6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4] ++ ([5, 6, 7, 8, 9, 10] ++ ([11, 12, 13, 14, 15])))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem
    · exact .inr (row1part0 n mem)
    · exact .inr (row1part1 n mem)
    · exact .inr (row1part2 n mem)
    · exact .inr (row1part3 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9] ++ ([-8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] ++ ([9, 10, 11, 12, 13] ++ ([14, 15])))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem
    · exact .inr (row2part0 n mem)
    · exact .inr (row2part1 n mem)
    · exact .inr (row2part2 n mem)
    · exact .inr (row2part3 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11] ++ ([-10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7] ++ ([8, 9, 10, 11, 12, 13, 14, 15]))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem
    · exact .inr (row3part0 n mem)
    · exact .inr (row3part1 n mem)
    · exact .inr (row3part2 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10, -9, -8] ++ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8] ++ ([9, 10, 11, 12, 13, 14, 15]))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem
    · exact .inr (row4part0 n mem)
    · exact .inr (row4part1 n mem)
    · exact .inr (row4part2 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11, -10] ++ ([-9, -8, -7, -6, -5, -4, -3, -2] ++ ([-1, 0, 1, 2, 3] ++ ([4, 5, 6, 7, 8, 9, 10] ++ ([11, 12, 13, 14, 15]))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem
    · exact .inr (row5part0 n mem)
    · exact .inr (row5part1 n mem)
    · exact .inr (row5part2 n mem)
    · exact .inr (row5part3 n mem)
    · exact .inr (row5part4 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11] ++ ([-10, -9, -8, -7, -6, -5, -4, -3, -2] ++ ([-1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9] ++ ([10, 11, 12, 13, 14, 15])))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem
    · exact .inr (row6part0 n mem)
    · exact .inr (row6part1 n mem)
    · exact .inr (row6part2 n mem)
    · exact .inr (row6part3 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12, -11] ++ ([-10, -9, -8, -7, -6] ++ ([-5, -4, -3, -2, -1, 0, 1] ++ ([2, 3, 4, 5, 6, 7] ++ ([8, 9, 10, 11] ++ ([12, 13, 14, 15])))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem
    · exact .inr (row7part0 n mem)
    · exact .inr (row7part1 n mem)
    · exact .inr (row7part2 n mem)
    · exact .inr (row7part3 n mem)
    · exact .inr (row7part4 n mem)
    · exact .inr (row7part5 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12] ++ ([-11, -10, -9, -8] ++ ([-7, -6, -5, -4, -3, -2] ++ ([-1, 0, 1, 2, 3, 4, 5, 6] ++ ([7, 8, 9, 10] ++ ([11, 12, 13] ++ ([14, 15]))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row8part0 n mem)
    · exact .inr (row8part1 n mem)
    · exact .inr (row8part2 n mem)
    · exact .inr (row8part3 n mem)
    · exact .inr (row8part4 n mem)
    · exact .inr (row8part5 n mem)
    · exact .inr (row8part6 n mem)

theorem closed : Refuted (Charts.plane[60]?.getD []) := by
  have eq : Charts.plane[60]?.getD [] = panel.pts.map lift := by decide +kernel
  rw [eq]
  exact sound (holes := holes) valid all_rows

end Second.P60
end

-- SecondTierP60Leaf
section
namespace Second.P60
open Charts

theorem smaller (p58 : Refuted (plane[58]?.getD [])) :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 :=
  P63.smaller p58 closed

end Second.P60
end

-- SecondTierP58Panel
section
namespace Second.P58
open AP

def panel : Panel := ⟨[(0, 0), (1, 0), (0, 1), (2, 1), (0, 2), (-1, 0)],
  [(-1, 0), (0, -1), (1, 0), (-1, -1), (2, 0), (0, 1), (-2, 0), (1, 1)],
  [(-2, -1), (0, -2), (1, -1), (1, -2), (-1, 1), (2, 1), (2, -1), (3, 1), (0, 2), (-1, 2), (-2, 1), (1, 2), (-3, -1), (-1, -2)],
  (0, 0), (0, 1), (0, 2), [(1, 0), (2, 1), (-1, 0)]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2048 in
theorem valid : panel.table := by
  unfold Panel.table
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes1 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨62,49,-2,0,-1,1⟩,⟨62,51,-2,0,1,1⟩,⟨48,51,-2,1,1,1⟩,⟨49,62,-1,1,-2,0⟩,⟨49,51,-1,1,1,1⟩,⟨51,62,1,1,-2,0⟩,⟨51,48,1,1,-2,1⟩,⟨51,49,1,1,-1,1⟩,⟨51,37,1,1,1,2⟩,⟨51,38,1,1,2,2⟩,⟨37,51,1,2,1,1⟩,⟨38,51,2,2,1,1⟩] else
  if n == -13 then [⟨58,46,-2,0,-1,1⟩,⟨58,48,-2,0,1,1⟩,⟨45,48,-2,1,1,1⟩,⟨46,58,-1,1,-2,0⟩,⟨46,48,-1,1,1,1⟩,⟨48,58,1,1,-2,0⟩,⟨48,45,1,1,-2,1⟩,⟨48,46,1,1,-1,1⟩,⟨48,35,1,1,1,2⟩,⟨48,36,1,1,2,2⟩,⟨35,48,1,2,1,1⟩,⟨36,48,2,2,1,1⟩] else
  if n == -12 then [⟨54,43,-2,0,-1,1⟩,⟨54,45,-2,0,1,1⟩,⟨42,45,-2,1,1,1⟩,⟨43,54,-1,1,-2,0⟩,⟨43,45,-1,1,1,1⟩,⟨45,54,1,1,-2,0⟩,⟨45,42,1,1,-2,1⟩,⟨45,43,1,1,-1,1⟩,⟨45,33,1,1,1,2⟩,⟨45,34,1,1,2,2⟩,⟨33,45,1,2,1,1⟩,⟨34,45,2,2,1,1⟩] else
  if n == -11 then [⟨50,40,-2,0,-1,1⟩,⟨50,42,-2,0,1,1⟩,⟨39,42,-2,1,1,1⟩,⟨40,50,-1,1,-2,0⟩,⟨40,42,-1,1,1,1⟩,⟨42,50,1,1,-2,0⟩,⟨42,39,1,1,-2,1⟩,⟨42,40,1,1,-1,1⟩,⟨42,31,1,1,1,2⟩,⟨42,32,1,1,2,2⟩,⟨31,42,1,2,1,1⟩,⟨32,42,2,2,1,1⟩] else
  if n == -10 then [⟨46,37,-2,0,-1,1⟩,⟨46,39,-2,0,1,1⟩,⟨36,39,-2,1,1,1⟩,⟨37,46,-1,1,-2,0⟩,⟨37,39,-1,1,1,1⟩,⟨39,46,1,1,-2,0⟩,⟨39,36,1,1,-2,1⟩,⟨39,37,1,1,-1,1⟩,⟨39,29,1,1,1,2⟩,⟨39,30,1,1,2,2⟩,⟨29,39,1,2,1,1⟩,⟨30,39,2,2,1,1⟩] else
  if n == -9 then [⟨42,34,-2,0,-1,1⟩,⟨42,36,-2,0,1,1⟩,⟨33,36,-2,1,1,1⟩,⟨34,42,-1,1,-2,0⟩,⟨34,36,-1,1,1,1⟩,⟨36,42,1,1,-2,0⟩,⟨36,33,1,1,-2,1⟩,⟨36,34,1,1,-1,1⟩,⟨36,27,1,1,1,2⟩,⟨36,28,1,1,2,2⟩,⟨27,36,1,2,1,1⟩,⟨28,36,2,2,1,1⟩] else
  if n == -8 then [⟨38,31,-2,0,-1,1⟩,⟨38,33,-2,0,1,1⟩,⟨30,33,-2,1,1,1⟩,⟨31,38,-1,1,-2,0⟩,⟨31,33,-1,1,1,1⟩,⟨33,38,1,1,-2,0⟩,⟨33,30,1,1,-2,1⟩,⟨33,31,1,1,-1,1⟩,⟨33,25,1,1,1,2⟩,⟨33,26,1,1,2,2⟩,⟨25,33,1,2,1,1⟩,⟨26,33,2,2,1,1⟩] else
  if n == -7 then [⟨33,30,4,1,1,1⟩,⟨34,28,-2,0,-1,1⟩,⟨34,30,-2,0,1,1⟩,⟨27,30,5,2,1,1⟩,⟨28,34,-1,1,-2,0⟩,⟨28,30,-1,1,1,1⟩,⟨30,33,1,1,4,1⟩,⟨30,34,1,1,-2,0⟩,⟨30,27,1,1,5,2⟩,⟨30,28,1,1,-1,1⟩,⟨30,23,1,1,1,2⟩,⟨30,24,1,1,2,2⟩,⟨23,30,1,2,1,1⟩,⟨24,30,2,2,1,1⟩] else
  if n == -6 then [⟨34,29,2,0,3,1⟩,⟨34,23,2,0,3,2⟩,⟨34,25,2,0,5,2⟩,⟨35,25,3,0,5,2⟩,⟨35,27,3,0,1,1⟩,⟨29,34,3,1,2,0⟩,⟨29,23,3,1,3,2⟩,⟨29,30,3,1,4,1⟩,⟨29,27,3,1,1,1⟩,⟨23,34,3,2,2,0⟩,⟨23,29,3,2,3,1⟩,⟨36,30,4,0,4,1⟩,⟨36,25,4,0,5,2⟩,⟨30,29,4,1,3,1⟩,⟨30,36,4,1,4,0⟩,⟨30,25,4,1,5,2⟩,⟨30,27,4,1,1,1⟩,⟨24,27,4,2,1,1⟩,⟨25,34,5,2,2,0⟩,⟨25,35,5,2,3,0⟩,⟨25,36,5,2,4,0⟩,⟨25,30,5,2,4,1⟩,⟨25,27,5,2,1,1⟩,⟨27,35,1,1,3,0⟩,⟨27,29,1,1,3,1⟩,⟨27,30,1,1,4,1⟩,⟨27,24,1,1,4,2⟩,⟨27,25,1,1,5,2⟩,⟨27,21,1,1,1,2⟩,⟨27,22,1,1,2,2⟩,⟨21,27,1,2,1,1⟩,⟨22,27,2,2,1,1⟩] else
  if n == 5 then [⟨15,22,2,-1,4,0⟩,⟨20,20,2,0,2,0⟩,⟨20,21,2,0,3,0⟩,⟨20,26,2,0,3,1⟩,⟨20,31,2,0,3,2⟩,⟨20,22,2,0,4,0⟩,⟨20,14,2,0,1,-1⟩,⟨16,26,3,-1,3,1⟩,⟨16,22,3,-1,4,0⟩,⟨16,24,3,-1,1,1⟩,⟨21,20,3,0,2,0⟩,⟨21,22,3,0,4,0⟩,⟨21,24,3,0,1,1⟩,⟨26,20,3,1,2,0⟩,⟨26,16,3,1,3,-1⟩,⟨26,24,3,1,1,1⟩,⟨31,20,3,2,2,0⟩,⟨22,15,4,0,2,-1⟩,⟨22,20,4,0,2,0⟩,⟨22,16,4,0,3,-1⟩,⟨22,21,4,0,3,0⟩,⟨22,22,4,0,4,0⟩,⟨22,27,4,0,4,1⟩,⟨22,24,4,0,1,1⟩,⟨27,22,4,1,4,0⟩,⟨27,13,4,1,0,-1⟩,⟨27,24,4,1,1,1⟩,⟨13,27,0,-1,4,1⟩,⟨14,20,1,-1,2,0⟩,⟨24,16,1,1,3,-1⟩,⟨24,21,1,1,3,0⟩,⟨24,26,1,1,3,1⟩,⟨24,22,1,1,4,0⟩,⟨24,27,1,1,4,1⟩,⟨24,29,1,1,1,2⟩,⟨24,30,1,1,2,2⟩,⟨29,24,1,2,1,1⟩,⟨30,24,2,2,1,1⟩] else
  if n == 6 then [⟨23,25,3,0,-1,1⟩,⟨23,22,3,0,2,0⟩,⟨18,25,-2,0,-1,1⟩,⟨18,27,-2,0,1,1⟩,⟨24,25,4,0,-1,1⟩,⟨24,27,4,0,1,1⟩,⟨30,27,4,1,1,1⟩,⟨25,23,-1,1,3,0⟩,⟨25,18,-1,1,-2,0⟩,⟨25,24,-1,1,4,0⟩,⟨25,27,-1,1,1,1⟩,⟨27,18,1,1,-2,0⟩,⟨27,24,1,1,4,0⟩,⟨27,30,1,1,4,1⟩,⟨27,25,1,1,-1,1⟩,⟨27,33,1,1,1,2⟩,⟨27,34,1,1,2,2⟩,⟨33,27,1,2,1,1⟩,⟨22,23,2,0,3,0⟩,⟨34,27,2,2,1,1⟩] else
  if n == 7 then [⟨20,28,-2,0,-1,1⟩,⟨20,30,-2,0,1,1⟩,⟨27,30,-2,1,1,1⟩,⟨28,20,-1,1,-2,0⟩,⟨28,30,-1,1,1,1⟩,⟨30,20,1,1,-2,0⟩,⟨30,27,1,1,-2,1⟩,⟨30,28,1,1,-1,1⟩,⟨30,37,1,1,1,2⟩,⟨30,38,1,1,2,2⟩,⟨37,30,1,2,1,1⟩,⟨38,30,2,2,1,1⟩] else
  if n == 8 then [⟨22,31,-2,0,-1,1⟩,⟨22,33,-2,0,1,1⟩,⟨30,33,-2,1,1,1⟩,⟨31,22,-1,1,-2,0⟩,⟨31,33,-1,1,1,1⟩,⟨33,22,1,1,-2,0⟩,⟨33,30,1,1,-2,1⟩,⟨33,31,1,1,-1,1⟩,⟨33,41,1,1,1,2⟩,⟨33,42,1,1,2,2⟩,⟨41,33,1,2,1,1⟩,⟨42,33,2,2,1,1⟩] else
  if n == 9 then [⟨24,34,-2,0,-1,1⟩,⟨24,36,-2,0,1,1⟩,⟨33,36,-2,1,1,1⟩,⟨34,24,-1,1,-2,0⟩,⟨34,36,-1,1,1,1⟩,⟨36,24,1,1,-2,0⟩,⟨36,33,1,1,-2,1⟩,⟨36,34,1,1,-1,1⟩,⟨36,45,1,1,1,2⟩,⟨36,46,1,1,2,2⟩,⟨45,36,1,2,1,1⟩,⟨46,36,2,2,1,1⟩] else
  if n == 10 then [⟨26,37,-2,0,-1,1⟩,⟨26,39,-2,0,1,1⟩,⟨36,39,-2,1,1,1⟩,⟨37,26,-1,1,-2,0⟩,⟨37,39,-1,1,1,1⟩,⟨39,26,1,1,-2,0⟩,⟨39,36,1,1,-2,1⟩,⟨39,37,1,1,-1,1⟩,⟨39,49,1,1,1,2⟩,⟨39,50,1,1,2,2⟩,⟨49,39,1,2,1,1⟩,⟨50,39,2,2,1,1⟩] else
  if n == 11 then [⟨28,40,-2,0,-1,1⟩,⟨28,42,-2,0,1,1⟩,⟨39,42,-2,1,1,1⟩,⟨40,28,-1,1,-2,0⟩,⟨40,42,-1,1,1,1⟩,⟨42,28,1,1,-2,0⟩,⟨42,39,1,1,-2,1⟩,⟨42,40,1,1,-1,1⟩,⟨42,53,1,1,1,2⟩,⟨42,54,1,1,2,2⟩,⟨53,42,1,2,1,1⟩,⟨54,42,2,2,1,1⟩] else
  if n == 12 then [⟨30,43,-2,0,-1,1⟩,⟨30,45,-2,0,1,1⟩,⟨42,45,-2,1,1,1⟩,⟨43,30,-1,1,-2,0⟩,⟨43,45,-1,1,1,1⟩,⟨45,30,1,1,-2,0⟩,⟨45,42,1,1,-2,1⟩,⟨45,43,1,1,-1,1⟩,⟨45,57,1,1,1,2⟩,⟨45,58,1,1,2,2⟩,⟨57,45,1,2,1,1⟩,⟨58,45,2,2,1,1⟩] else
  if n == 13 then [⟨32,46,-2,0,-1,1⟩,⟨32,48,-2,0,1,1⟩,⟨45,48,-2,1,1,1⟩,⟨46,32,-1,1,-2,0⟩,⟨46,48,-1,1,1,1⟩,⟨48,32,1,1,-2,0⟩,⟨48,45,1,1,-2,1⟩,⟨48,46,1,1,-1,1⟩,⟨48,61,1,1,1,2⟩,⟨48,62,1,1,2,2⟩,⟨61,48,1,2,1,1⟩,⟨62,48,2,2,1,1⟩] else
  if n == 14 then [⟨34,49,-2,0,-1,1⟩,⟨34,51,-2,0,1,1⟩,⟨48,51,-2,1,1,1⟩,⟨49,34,-1,1,-2,0⟩,⟨49,51,-1,1,1,1⟩,⟨51,34,1,1,-2,0⟩,⟨51,48,1,1,-2,1⟩,⟨51,49,1,1,-1,1⟩,⟨51,65,1,1,1,2⟩,⟨51,66,1,1,2,2⟩,⟨65,51,1,2,1,1⟩,⟨66,51,2,2,1,1⟩] else
  if n == 15 then [⟨36,52,-2,0,-1,1⟩,⟨36,54,-2,0,1,1⟩,⟨51,54,-2,1,1,1⟩,⟨52,36,-1,1,-2,0⟩,⟨52,54,-1,1,1,1⟩,⟨54,36,1,1,-2,0⟩,⟨54,51,1,1,-2,1⟩,⟨54,52,1,1,-1,1⟩,⟨54,69,1,1,1,2⟩,⟨54,70,1,1,2,2⟩,⟨69,54,1,2,1,1⟩,⟨70,54,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes2 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨65,59,4,1,1,1⟩,⟨67,55,-2,0,-1,1⟩,⟨67,59,-2,0,1,1⟩,⟨53,59,5,2,1,1⟩,⟨55,67,-1,1,-2,0⟩,⟨55,59,-1,1,1,1⟩,⟨59,65,1,1,4,1⟩,⟨59,67,1,1,-2,0⟩,⟨59,53,1,1,5,2⟩,⟨59,55,1,1,-1,1⟩,⟨59,45,1,1,1,2⟩,⟨59,47,1,1,2,2⟩,⟨45,59,1,2,1,1⟩,⟨47,59,2,2,1,1⟩] else
  if n == -13 then [⟨63,52,-2,0,-1,1⟩,⟨63,56,-2,0,1,1⟩,⟨50,56,-2,1,1,1⟩,⟨52,63,-1,1,-2,0⟩,⟨52,56,-1,1,1,1⟩,⟨56,63,1,1,-2,0⟩,⟨56,50,1,1,-2,1⟩,⟨56,52,1,1,-1,1⟩,⟨56,43,1,1,1,2⟩,⟨56,45,1,1,2,2⟩,⟨43,56,1,2,1,1⟩,⟨45,56,2,2,1,1⟩] else
  if n == -12 then [⟨67,57,2,0,3,1⟩,⟨67,45,2,0,3,2⟩,⟨67,49,2,0,5,2⟩,⟨69,49,3,0,5,2⟩,⟨69,53,3,0,1,1⟩,⟨57,67,3,1,2,0⟩,⟨57,45,3,1,3,2⟩,⟨57,59,3,1,4,1⟩,⟨57,53,3,1,1,1⟩,⟨45,67,3,2,2,0⟩,⟨45,57,3,2,3,1⟩,⟨71,59,4,0,4,1⟩,⟨71,49,4,0,5,2⟩,⟨59,57,4,1,3,1⟩,⟨59,71,4,1,4,0⟩,⟨59,49,4,1,5,2⟩,⟨59,53,4,1,1,1⟩,⟨47,53,4,2,1,1⟩,⟨49,67,5,2,2,0⟩,⟨49,69,5,2,3,0⟩,⟨49,71,5,2,4,0⟩,⟨49,59,5,2,4,1⟩,⟨49,53,5,2,1,1⟩,⟨53,69,1,1,3,0⟩,⟨53,57,1,1,3,1⟩,⟨53,59,1,1,4,1⟩,⟨53,47,1,1,4,2⟩,⟨53,49,1,1,5,2⟩,⟨53,41,1,1,1,2⟩,⟨53,43,1,1,2,2⟩,⟨41,53,1,2,1,1⟩,⟨43,53,2,2,1,1⟩] else
  if n == -11 then [⟨55,46,-2,0,-1,1⟩,⟨55,50,-2,0,1,1⟩,⟨44,50,-2,1,1,1⟩,⟨46,55,-1,1,-2,0⟩,⟨46,50,-1,1,1,1⟩,⟨50,55,1,1,-2,0⟩,⟨50,44,1,1,-2,1⟩,⟨50,46,1,1,-1,1⟩,⟨50,39,1,1,1,2⟩,⟨50,41,1,1,2,2⟩,⟨39,50,1,2,1,1⟩,⟨41,50,2,2,1,1⟩] else
  if n == -9 then [⟨47,40,-2,0,-1,1⟩,⟨47,44,-2,0,1,1⟩,⟨38,44,-2,1,1,1⟩,⟨40,47,-1,1,-2,0⟩,⟨40,44,-1,1,1,1⟩,⟨44,47,1,1,-2,0⟩,⟨44,38,1,1,-2,1⟩,⟨44,40,1,1,-1,1⟩,⟨44,35,1,1,1,2⟩,⟨44,37,1,1,2,2⟩,⟨35,44,1,2,1,1⟩,⟨37,44,2,2,1,1⟩] else
  if n == -7 then [⟨42,44,3,1,4,1⟩,⟨44,42,4,1,3,1⟩,⟨44,38,4,1,1,1⟩,⟨37,39,4,2,5,2⟩,⟨39,37,5,2,4,2⟩,⟨39,34,5,2,-1,1⟩,⟨39,38,5,2,1,1⟩,⟨32,38,-2,1,1,1⟩,⟨34,39,-1,1,5,2⟩,⟨34,38,-1,1,1,1⟩,⟨38,44,1,1,4,1⟩,⟨38,39,1,1,5,2⟩,⟨38,32,1,1,-2,1⟩,⟨38,34,1,1,-1,1⟩,⟨38,31,1,1,1,2⟩,⟨38,33,1,1,2,2⟩,⟨31,38,1,2,1,1⟩,⟨33,38,2,2,1,1⟩] else
  if n == 5 then [⟨24,28,2,-1,-1,1⟩,⟨21,28,-2,0,-1,1⟩,⟨21,32,-2,0,1,1⟩,⟨26,31,3,-1,3,0⟩,⟨26,28,3,-1,-1,1⟩,⟨26,32,3,-1,1,1⟩,⟨31,26,3,0,3,-1⟩,⟨31,28,3,0,-1,1⟩,⟨31,33,3,0,4,0⟩,⟨31,32,3,0,1,1⟩,⟨31,29,3,0,2,0⟩,⟨36,29,3,1,2,0⟩,⟨28,24,-1,1,2,-1⟩,⟨28,21,-1,1,-2,0⟩,⟨28,26,-1,1,3,-1⟩,⟨28,31,-1,1,3,0⟩,⟨28,33,-1,1,4,0⟩,⟨28,32,-1,1,1,1⟩,⟨33,31,4,0,3,0⟩,⟨33,28,4,0,-1,1⟩,⟨38,32,4,1,1,1⟩,⟨32,21,1,1,-2,0⟩,⟨32,26,1,1,3,-1⟩,⟨32,31,1,1,3,0⟩,⟨32,28,1,1,-1,1⟩,⟨32,38,1,1,4,1⟩,⟨32,37,1,1,1,2⟩,⟨32,39,1,1,2,2⟩,⟨37,32,1,2,1,1⟩,⟨29,31,2,0,3,0⟩,⟨29,36,2,0,3,1⟩,⟨39,32,2,2,1,1⟩] else
  if n == 7 then [⟨25,34,-2,0,-1,1⟩,⟨25,38,-2,0,1,1⟩,⟨32,38,-2,1,1,1⟩,⟨34,25,-1,1,-2,0⟩,⟨34,38,-1,1,1,1⟩,⟨38,25,1,1,-2,0⟩,⟨38,32,1,1,-2,1⟩,⟨38,34,1,1,-1,1⟩,⟨38,45,1,1,1,2⟩,⟨38,47,1,1,2,2⟩,⟨45,38,1,2,1,1⟩,⟨47,38,2,2,1,1⟩] else
  if n == 9 then [⟨29,40,-2,0,-1,1⟩,⟨29,44,-2,0,1,1⟩,⟨38,44,-2,1,1,1⟩,⟨40,29,-1,1,-2,0⟩,⟨40,44,-1,1,1,1⟩,⟨44,29,1,1,-2,0⟩,⟨44,38,1,1,-2,1⟩,⟨44,40,1,1,-1,1⟩,⟨44,53,1,1,1,2⟩,⟨44,55,1,1,2,2⟩,⟨53,44,1,2,1,1⟩,⟨55,44,2,2,1,1⟩] else
  if n == 10 then [⟨29,43,2,-1,4,0⟩,⟨39,39,2,0,2,0⟩,⟨39,41,2,0,3,0⟩,⟨39,51,2,0,3,1⟩,⟨39,61,2,0,3,2⟩,⟨39,43,2,0,4,0⟩,⟨39,27,2,0,1,-1⟩,⟨31,51,3,-1,3,1⟩,⟨31,43,3,-1,4,0⟩,⟨31,47,3,-1,1,1⟩,⟨41,39,3,0,2,0⟩,⟨41,43,3,0,4,0⟩,⟨41,47,3,0,1,1⟩,⟨51,39,3,1,2,0⟩,⟨51,31,3,1,3,-1⟩,⟨51,47,3,1,1,1⟩,⟨61,39,3,2,2,0⟩,⟨43,29,4,0,2,-1⟩,⟨43,39,4,0,2,0⟩,⟨43,31,4,0,3,-1⟩,⟨43,41,4,0,3,0⟩,⟨43,43,4,0,4,0⟩,⟨43,53,4,0,4,1⟩,⟨43,47,4,0,1,1⟩,⟨53,43,4,1,4,0⟩,⟨53,25,4,1,0,-1⟩,⟨53,47,4,1,1,1⟩,⟨25,53,0,-1,4,1⟩,⟨27,39,1,-1,2,0⟩,⟨47,31,1,1,3,-1⟩,⟨47,41,1,1,3,0⟩,⟨47,51,1,1,3,1⟩,⟨47,43,1,1,4,0⟩,⟨47,53,1,1,4,1⟩,⟨47,57,1,1,1,2⟩,⟨47,59,1,1,2,2⟩,⟨57,47,1,2,1,1⟩,⟨59,47,2,2,1,1⟩] else
  if n == 11 then [⟨33,46,-2,0,-1,1⟩,⟨33,50,-2,0,1,1⟩,⟨44,50,-2,1,1,1⟩,⟨46,33,-1,1,-2,0⟩,⟨46,50,-1,1,1,1⟩,⟨50,33,1,1,-2,0⟩,⟨50,44,1,1,-2,1⟩,⟨50,46,1,1,-1,1⟩,⟨50,61,1,1,1,2⟩,⟨50,63,1,1,2,2⟩,⟨61,50,1,2,1,1⟩,⟨63,50,2,2,1,1⟩] else
  if n == 12 then [⟨45,49,3,0,-1,1⟩,⟨45,43,3,0,2,0⟩,⟨35,49,-2,0,-1,1⟩,⟨35,53,-2,0,1,1⟩,⟨47,49,4,0,-1,1⟩,⟨47,53,4,0,1,1⟩,⟨59,53,4,1,1,1⟩,⟨49,45,-1,1,3,0⟩,⟨49,35,-1,1,-2,0⟩,⟨49,47,-1,1,4,0⟩,⟨49,53,-1,1,1,1⟩,⟨53,35,1,1,-2,0⟩,⟨53,47,1,1,4,0⟩,⟨53,59,1,1,4,1⟩,⟨53,49,1,1,-1,1⟩,⟨53,65,1,1,1,2⟩,⟨53,67,1,1,2,2⟩,⟨65,53,1,2,1,1⟩,⟨43,45,2,0,3,0⟩,⟨67,53,2,2,1,1⟩] else
  if n == 13 then [⟨37,52,-2,0,-1,1⟩,⟨37,56,-2,0,1,1⟩,⟨50,56,-2,1,1,1⟩,⟨52,37,-1,1,-2,0⟩,⟨52,56,-1,1,1,1⟩,⟨56,37,1,1,-2,0⟩,⟨56,50,1,1,-2,1⟩,⟨56,52,1,1,-1,1⟩,⟨56,69,1,1,1,2⟩,⟨56,71,1,1,2,2⟩,⟨69,56,1,2,1,1⟩,⟨71,56,2,2,1,1⟩] else
  if n == 14 then [⟨39,55,-2,0,-1,1⟩,⟨39,59,-2,0,1,1⟩,⟨53,59,-2,1,1,1⟩,⟨55,39,-1,1,-2,0⟩,⟨55,59,-1,1,1,1⟩,⟨59,39,1,1,-2,0⟩,⟨59,53,1,1,-2,1⟩,⟨59,55,1,1,-1,1⟩,⟨59,73,1,1,1,2⟩,⟨59,75,1,1,2,2⟩,⟨73,59,1,2,1,1⟩,⟨75,59,2,2,1,1⟩] else
  if n == 15 then [⟨41,58,-2,0,-1,1⟩,⟨41,62,-2,0,1,1⟩,⟨56,62,-2,1,1,1⟩,⟨58,41,-1,1,-2,0⟩,⟨58,62,-1,1,1,1⟩,⟨62,41,1,1,-2,0⟩,⟨62,56,1,1,-2,1⟩,⟨62,58,1,1,-1,1⟩,⟨62,77,1,1,1,2⟩,⟨62,79,1,1,2,2⟩,⟨77,62,1,2,1,1⟩,⟨79,62,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes3 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨72,61,-2,0,-1,1⟩,⟨72,67,-2,0,1,1⟩,⟨58,67,-2,1,1,1⟩,⟨61,72,-1,1,-2,0⟩,⟨61,67,-1,1,1,1⟩,⟨67,72,1,1,-2,0⟩,⟨67,58,1,1,-2,1⟩,⟨67,61,1,1,-1,1⟩,⟨67,53,1,1,1,2⟩,⟨67,56,1,1,2,2⟩,⟨53,67,1,2,1,1⟩,⟨56,67,2,2,1,1⟩] else
  if n == -13 then [⟨68,58,-2,0,-1,1⟩,⟨68,64,-2,0,1,1⟩,⟨55,64,-2,1,1,1⟩,⟨58,68,-1,1,-2,0⟩,⟨58,64,-1,1,1,1⟩,⟨64,68,1,1,-2,0⟩,⟨64,55,1,1,-2,1⟩,⟨64,58,1,1,-1,1⟩,⟨64,51,1,1,1,2⟩,⟨64,54,1,1,2,2⟩,⟨51,64,1,2,1,1⟩,⟨54,64,2,2,1,1⟩] else
  if n == -11 then [⟨60,52,-2,0,-1,1⟩,⟨60,58,-2,0,1,1⟩,⟨49,58,-2,1,1,1⟩,⟨52,60,-1,1,-2,0⟩,⟨52,58,-1,1,1,1⟩,⟨58,60,1,1,-2,0⟩,⟨58,49,1,1,-2,1⟩,⟨58,52,1,1,-1,1⟩,⟨58,47,1,1,1,2⟩,⟨58,50,1,1,2,2⟩,⟨47,58,1,2,1,1⟩,⟨50,58,2,2,1,1⟩] else
  if n == -10 then [⟨56,49,-2,0,-1,1⟩,⟨56,55,-2,0,1,1⟩,⟨46,55,-2,1,1,1⟩,⟨49,56,-1,1,-2,0⟩,⟨49,55,-1,1,1,1⟩,⟨55,56,1,1,-2,0⟩,⟨55,46,1,1,-2,1⟩,⟨55,49,1,1,-1,1⟩,⟨55,45,1,1,1,2⟩,⟨55,48,1,1,2,2⟩,⟨45,55,1,2,1,1⟩,⟨48,55,2,2,1,1⟩] else
  if n == -8 then [⟨48,43,-2,0,-1,1⟩,⟨48,49,-2,0,1,1⟩,⟨40,49,-2,1,1,1⟩,⟨43,48,-1,1,-2,0⟩,⟨43,49,-1,1,1,1⟩,⟨49,48,1,1,-2,0⟩,⟨49,40,1,1,-2,1⟩,⟨49,43,1,1,-1,1⟩,⟨49,41,1,1,1,2⟩,⟨49,44,1,1,2,2⟩,⟨41,49,1,2,1,1⟩,⟨44,49,2,2,1,1⟩] else
  if n == -7 then [⟨44,40,-2,0,-1,1⟩,⟨44,46,-2,0,1,1⟩,⟨37,46,-2,1,1,1⟩,⟨40,44,-1,1,-2,0⟩,⟨40,46,-1,1,1,1⟩,⟨46,44,1,1,-2,0⟩,⟨46,37,1,1,-2,1⟩,⟨46,40,1,1,-1,1⟩,⟨46,39,1,1,1,2⟩,⟨46,42,1,1,2,2⟩,⟨39,46,1,2,1,1⟩,⟨42,46,2,2,1,1⟩] else
  if n == -5 then [⟨35,49,1,2,4,1⟩,⟨35,47,1,2,5,2⟩,⟨35,40,1,2,1,1⟩,⟨38,46,2,2,3,1⟩,⟨38,41,2,2,3,2⟩,⟨38,36,2,2,3,3⟩,⟨38,44,2,2,4,2⟩,⟨38,40,2,2,1,1⟩,⟨33,36,2,3,3,3⟩,⟨46,38,3,1,2,2⟩,⟨46,41,3,1,3,2⟩,⟨41,38,3,2,2,2⟩,⟨41,46,3,2,3,1⟩,⟨41,36,3,2,3,3⟩,⟨41,40,3,2,1,1⟩,⟨36,38,3,3,2,2⟩,⟨36,33,3,3,2,3⟩,⟨36,41,3,3,3,2⟩,⟨36,44,3,3,4,2⟩,⟨36,34,3,3,-1,1⟩,⟨36,40,3,3,1,1⟩,⟨31,40,-2,1,1,1⟩,⟨49,35,4,1,1,2⟩,⟨44,38,4,2,2,2⟩,⟨44,36,4,2,3,3⟩,⟨34,36,-1,1,3,3⟩,⟨34,40,-1,1,1,1⟩,⟨47,35,5,2,1,2⟩,⟨40,35,1,1,1,2⟩,⟨40,38,1,1,2,2⟩,⟨40,41,1,1,3,2⟩,⟨40,36,1,1,3,3⟩,⟨40,31,1,1,-2,1⟩,⟨40,34,1,1,-1,1⟩] else
  if n == 4 then [⟨24,31,-2,0,-1,1⟩,⟨24,37,-2,0,1,1⟩,⟨28,32,2,-2,2,-1⟩,⟨28,37,2,-2,1,1⟩,⟨32,28,2,-1,2,-2⟩,⟨32,36,2,-1,2,0⟩,⟨32,31,2,-1,-1,1⟩,⟨32,35,2,-1,3,-1⟩,⟨36,32,2,0,2,-1⟩,⟨36,36,2,0,2,0⟩,⟨36,29,2,0,1,-1⟩,⟨31,24,-1,1,-2,0⟩,⟨31,32,-1,1,2,-1⟩,⟨31,35,-1,1,3,-1⟩,⟨31,37,-1,1,1,1⟩,⟨35,32,3,-1,2,-1⟩,⟨35,31,3,-1,-1,1⟩,⟨39,37,3,0,1,1⟩,⟨29,36,1,-1,2,0⟩,⟨37,24,1,1,-2,0⟩,⟨37,28,1,1,2,-2⟩,⟨37,31,1,1,-1,1⟩,⟨37,39,1,1,3,0⟩,⟨37,41,1,1,1,2⟩,⟨37,44,1,1,2,2⟩,⟨41,37,1,2,1,1⟩,⟨44,37,2,2,1,1⟩] else
  if n == 5 then [⟨26,34,-2,0,-1,1⟩,⟨26,40,-2,0,1,1⟩,⟨31,40,-2,1,1,1⟩,⟨41,38,3,0,2,0⟩,⟨34,26,-1,1,-2,0⟩,⟨34,40,-1,1,1,1⟩,⟨40,26,1,1,-2,0⟩,⟨40,31,1,1,-2,1⟩,⟨40,34,1,1,-1,1⟩,⟨40,45,1,1,1,2⟩,⟨40,48,1,1,2,2⟩,⟨45,40,1,2,1,1⟩,⟨38,41,2,0,3,0⟩,⟨48,40,2,2,1,1⟩] else
  if n == 7 then [⟨30,40,-2,0,-1,1⟩,⟨30,46,-2,0,1,1⟩,⟨37,46,-2,1,1,1⟩,⟨40,30,-1,1,-2,0⟩,⟨40,46,-1,1,1,1⟩,⟨46,30,1,1,-2,0⟩,⟨46,37,1,1,-2,1⟩,⟨46,40,1,1,-1,1⟩,⟨46,53,1,1,1,2⟩,⟨46,56,1,1,2,2⟩,⟨53,46,1,2,1,1⟩,⟨56,46,2,2,1,1⟩] else
  if n == 8 then [⟨32,43,-2,0,-1,1⟩,⟨32,49,-2,0,1,1⟩,⟨40,49,-2,1,1,1⟩,⟨43,32,-1,1,-2,0⟩,⟨43,49,-1,1,1,1⟩,⟨49,32,1,1,-2,0⟩,⟨49,40,1,1,-2,1⟩,⟨49,43,1,1,-1,1⟩,⟨49,57,1,1,1,2⟩,⟨49,60,1,1,2,2⟩,⟨57,49,1,2,1,1⟩,⟨60,49,2,2,1,1⟩] else
  if n == 10 then [⟨36,49,-2,0,-1,1⟩,⟨36,55,-2,0,1,1⟩,⟨46,55,-2,1,1,1⟩,⟨49,36,-1,1,-2,0⟩,⟨49,55,-1,1,1,1⟩,⟨55,36,1,1,-2,0⟩,⟨55,46,1,1,-2,1⟩,⟨55,49,1,1,-1,1⟩,⟨55,65,1,1,1,2⟩,⟨55,68,1,1,2,2⟩,⟨65,55,1,2,1,1⟩,⟨68,55,2,2,1,1⟩] else
  if n == 11 then [⟨38,52,-2,0,-1,1⟩,⟨38,58,-2,0,1,1⟩,⟨49,58,-2,1,1,1⟩,⟨52,38,-1,1,-2,0⟩,⟨52,58,-1,1,1,1⟩,⟨58,38,1,1,-2,0⟩,⟨58,49,1,1,-2,1⟩,⟨58,52,1,1,-1,1⟩,⟨58,69,1,1,1,2⟩,⟨58,72,1,1,2,2⟩,⟨69,58,1,2,1,1⟩,⟨72,58,2,2,1,1⟩] else
  if n == 13 then [⟨42,58,-2,0,-1,1⟩,⟨42,64,-2,0,1,1⟩,⟨55,64,-2,1,1,1⟩,⟨58,42,-1,1,-2,0⟩,⟨58,64,-1,1,1,1⟩,⟨64,42,1,1,-2,0⟩,⟨64,55,1,1,-2,1⟩,⟨64,58,1,1,-1,1⟩,⟨64,77,1,1,1,2⟩,⟨64,80,1,1,2,2⟩,⟨77,64,1,2,1,1⟩,⟨80,64,2,2,1,1⟩] else
  if n == 14 then [⟨44,61,-2,0,-1,1⟩,⟨44,67,-2,0,1,1⟩,⟨58,67,-2,1,1,1⟩,⟨61,44,-1,1,-2,0⟩,⟨61,67,-1,1,1,1⟩,⟨67,44,1,1,-2,0⟩,⟨67,58,1,1,-2,1⟩,⟨67,61,1,1,-1,1⟩,⟨67,81,1,1,1,2⟩,⟨67,84,1,1,2,2⟩,⟨81,67,1,2,1,1⟩,⟨84,67,2,2,1,1⟩] else
  if n == 15 then [⟨43,64,2,-1,4,0⟩,⟨58,58,2,0,2,0⟩,⟨58,61,2,0,3,0⟩,⟨58,76,2,0,3,1⟩,⟨58,91,2,0,3,2⟩,⟨58,64,2,0,4,0⟩,⟨58,40,2,0,1,-1⟩,⟨46,76,3,-1,3,1⟩,⟨46,64,3,-1,4,0⟩,⟨46,70,3,-1,1,1⟩,⟨61,58,3,0,2,0⟩,⟨61,64,3,0,4,0⟩,⟨61,70,3,0,1,1⟩,⟨76,58,3,1,2,0⟩,⟨76,46,3,1,3,-1⟩,⟨76,70,3,1,1,1⟩,⟨91,58,3,2,2,0⟩,⟨64,43,4,0,2,-1⟩,⟨64,58,4,0,2,0⟩,⟨64,46,4,0,3,-1⟩,⟨64,61,4,0,3,0⟩,⟨64,64,4,0,4,0⟩,⟨64,79,4,0,4,1⟩,⟨64,70,4,0,1,1⟩,⟨79,64,4,1,4,0⟩,⟨79,37,4,1,0,-1⟩,⟨79,70,4,1,1,1⟩,⟨37,79,0,-1,4,1⟩,⟨40,58,1,-1,2,0⟩,⟨70,46,1,1,3,-1⟩,⟨70,61,1,1,3,0⟩,⟨70,76,1,1,3,1⟩,⟨70,64,1,1,4,0⟩,⟨70,79,1,1,4,1⟩,⟨70,85,1,1,1,2⟩,⟨70,88,1,1,2,2⟩,⟨85,70,1,2,1,1⟩,⟨88,70,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes4 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨83,87,3,1,4,1⟩,⟨87,83,4,1,3,1⟩,⟨87,75,4,1,1,1⟩,⟨73,77,4,2,5,2⟩,⟨77,73,5,2,4,2⟩,⟨77,67,5,2,-1,1⟩,⟨77,75,5,2,1,1⟩,⟨63,75,-2,1,1,1⟩,⟨67,77,-1,1,5,2⟩,⟨67,75,-1,1,1,1⟩,⟨75,87,1,1,4,1⟩,⟨75,77,1,1,5,2⟩,⟨75,63,1,1,-2,1⟩,⟨75,67,1,1,-1,1⟩,⟨75,61,1,1,1,2⟩,⟨75,65,1,1,2,2⟩,⟨61,75,1,2,1,1⟩,⟨65,75,2,2,1,1⟩] else
  if n == -13 then [⟨73,64,-2,0,-1,1⟩,⟨73,72,-2,0,1,1⟩,⟨60,72,-2,1,1,1⟩,⟨64,73,-1,1,-2,0⟩,⟨64,72,-1,1,1,1⟩,⟨72,73,1,1,-2,0⟩,⟨72,60,1,1,-2,1⟩,⟨72,64,1,1,-1,1⟩,⟨72,59,1,1,1,2⟩,⟨72,63,1,1,2,2⟩,⟨59,72,1,2,1,1⟩,⟨63,72,2,2,1,1⟩] else
  if n == -11 then [⟨65,58,-2,0,-1,1⟩,⟨65,66,-2,0,1,1⟩,⟨54,66,-2,1,1,1⟩,⟨58,65,-1,1,-2,0⟩,⟨58,66,-1,1,1,1⟩,⟨66,65,1,1,-2,0⟩,⟨66,54,1,1,-2,1⟩,⟨66,58,1,1,-1,1⟩,⟨66,55,1,1,1,2⟩,⟨66,59,1,1,2,2⟩,⟨55,66,1,2,1,1⟩,⟨59,66,2,2,1,1⟩] else
  if n == -9 then [⟨57,52,-2,0,-1,1⟩,⟨57,60,-2,0,1,1⟩,⟨48,60,-2,1,1,1⟩,⟨52,57,-1,1,-2,0⟩,⟨52,60,-1,1,1,1⟩,⟨60,57,1,1,-2,0⟩,⟨60,48,1,1,-2,1⟩,⟨60,52,1,1,-1,1⟩,⟨60,51,1,1,1,2⟩,⟨60,55,1,1,2,2⟩,⟨51,60,1,2,1,1⟩,⟨55,60,2,2,1,1⟩] else
  if n == -7 then [⟨49,46,-2,0,-1,1⟩,⟨49,54,-2,0,1,1⟩,⟨42,54,-2,1,1,1⟩,⟨46,49,-1,1,-2,0⟩,⟨46,54,-1,1,1,1⟩,⟨54,49,1,1,-2,0⟩,⟨54,42,1,1,-2,1⟩,⟨54,46,1,1,-1,1⟩,⟨54,47,1,1,1,2⟩,⟨54,51,1,1,2,2⟩,⟨47,54,1,2,1,1⟩,⟨51,54,2,2,1,1⟩] else
  if n == -5 then [⟨41,40,-2,0,-1,1⟩,⟨41,48,-2,0,1,1⟩,⟨36,48,-2,1,1,1⟩,⟨40,41,-1,1,-2,0⟩,⟨40,48,-1,1,1,1⟩,⟨48,41,1,1,-2,0⟩,⟨48,36,1,1,-2,1⟩,⟨48,40,1,1,-1,1⟩,⟨48,43,1,1,1,2⟩,⟨48,47,1,1,2,2⟩,⟨43,48,1,2,1,1⟩,⟨47,48,2,2,1,1⟩] else
  if n == -3 then [⟨32,42,0,3,1,1⟩,⟨39,43,1,2,2,2⟩,⟨39,47,1,2,3,2⟩,⟨39,44,1,2,3,3⟩,⟨39,42,1,2,1,1⟩,⟨36,43,1,3,2,2⟩,⟨36,40,1,3,2,3⟩,⟨36,42,1,3,1,1⟩,⟨33,40,1,4,2,3⟩,⟨33,34,1,4,-1,1⟩,⟨33,42,1,4,1,1⟩,⟨30,42,-2,1,1,1⟩,⟨43,39,2,2,1,2⟩,⟨43,36,2,2,1,3⟩,⟨43,40,2,2,2,3⟩,⟨43,42,2,2,1,1⟩,⟨40,36,2,3,1,3⟩,⟨40,33,2,3,1,4⟩,⟨40,43,2,3,2,2⟩,⟨40,44,2,3,3,3⟩,⟨34,33,-1,1,1,4⟩,⟨34,42,-1,1,1,1⟩,⟨47,39,3,2,1,2⟩,⟨44,39,3,3,1,2⟩,⟨44,40,3,3,2,3⟩,⟨42,32,1,1,0,3⟩,⟨42,39,1,1,1,2⟩,⟨42,36,1,1,1,3⟩,⟨42,33,1,1,1,4⟩,⟨42,30,1,1,-2,1⟩,⟨42,43,1,1,2,2⟩,⟨42,34,1,1,-1,1⟩] else
  if n == 3 then [⟨27,34,-2,0,-1,1⟩,⟨27,42,-2,0,1,1⟩,⟨30,42,-2,1,1,1⟩,⟨33,37,1,-2,2,-2⟩,⟨36,43,1,-1,2,0⟩,⟨34,27,-1,1,-2,0⟩,⟨34,42,-1,1,1,1⟩,⟨37,33,2,-2,1,-2⟩,⟨43,36,2,0,1,-1⟩,⟨42,27,1,1,-2,0⟩,⟨42,30,1,1,-2,1⟩,⟨42,34,1,1,-1,1⟩,⟨42,45,1,1,1,2⟩,⟨42,49,1,1,2,2⟩,⟨45,42,1,2,1,1⟩,⟨49,42,2,2,1,1⟩] else
  if n == 5 then [⟨31,40,-2,0,-1,1⟩,⟨31,48,-2,0,1,1⟩,⟨36,48,-2,1,1,1⟩,⟨40,31,-1,1,-2,0⟩,⟨40,48,-1,1,1,1⟩,⟨48,31,1,1,-2,0⟩,⟨48,36,1,1,-2,1⟩,⟨48,40,1,1,-1,1⟩,⟨48,53,1,1,1,2⟩,⟨48,57,1,1,2,2⟩,⟨53,48,1,2,1,1⟩,⟨57,48,2,2,1,1⟩] else
  if n == 7 then [⟨35,46,-2,0,-1,1⟩,⟨35,54,-2,0,1,1⟩,⟨42,54,-2,1,1,1⟩,⟨46,35,-1,1,-2,0⟩,⟨46,54,-1,1,1,1⟩,⟨54,35,1,1,-2,0⟩,⟨54,42,1,1,-2,1⟩,⟨54,46,1,1,-1,1⟩,⟨54,61,1,1,1,2⟩,⟨54,65,1,1,2,2⟩,⟨61,54,1,2,1,1⟩,⟨65,54,2,2,1,1⟩] else
  if n == 9 then [⟨39,52,-2,0,-1,1⟩,⟨39,60,-2,0,1,1⟩,⟨48,60,-2,1,1,1⟩,⟨52,39,-1,1,-2,0⟩,⟨52,60,-1,1,1,1⟩,⟨60,39,1,1,-2,0⟩,⟨60,48,1,1,-2,1⟩,⟨60,52,1,1,-1,1⟩,⟨60,69,1,1,1,2⟩,⟨60,73,1,1,2,2⟩,⟨69,60,1,2,1,1⟩,⟨73,60,2,2,1,1⟩] else
  if n == 10 then [⟨47,55,2,-1,-1,1⟩,⟨41,55,-2,0,-1,1⟩,⟨41,63,-2,0,1,1⟩,⟨51,61,3,-1,3,0⟩,⟨51,55,3,-1,-1,1⟩,⟨51,63,3,-1,1,1⟩,⟨61,51,3,0,3,-1⟩,⟨61,55,3,0,-1,1⟩,⟨61,65,3,0,4,0⟩,⟨61,63,3,0,1,1⟩,⟨61,57,3,0,2,0⟩,⟨71,57,3,1,2,0⟩,⟨55,47,-1,1,2,-1⟩,⟨55,41,-1,1,-2,0⟩,⟨55,51,-1,1,3,-1⟩,⟨55,61,-1,1,3,0⟩,⟨55,65,-1,1,4,0⟩,⟨55,63,-1,1,1,1⟩,⟨65,61,4,0,3,0⟩,⟨65,55,4,0,-1,1⟩,⟨75,63,4,1,1,1⟩,⟨63,41,1,1,-2,0⟩,⟨63,51,1,1,3,-1⟩,⟨63,61,1,1,3,0⟩,⟨63,55,1,1,-1,1⟩,⟨63,75,1,1,4,1⟩,⟨63,73,1,1,1,2⟩,⟨63,77,1,1,2,2⟩,⟨73,63,1,2,1,1⟩,⟨57,61,2,0,3,0⟩,⟨57,71,2,0,3,1⟩,⟨77,63,2,2,1,1⟩] else
  if n == 11 then [⟨43,58,-2,0,-1,1⟩,⟨43,66,-2,0,1,1⟩,⟨54,66,-2,1,1,1⟩,⟨58,43,-1,1,-2,0⟩,⟨58,66,-1,1,1,1⟩,⟨66,43,1,1,-2,0⟩,⟨66,54,1,1,-2,1⟩,⟨66,58,1,1,-1,1⟩,⟨66,77,1,1,1,2⟩,⟨66,81,1,1,2,2⟩,⟨77,66,1,2,1,1⟩,⟨81,66,2,2,1,1⟩] else
  if n == 13 then [⟨47,64,-2,0,-1,1⟩,⟨47,72,-2,0,1,1⟩,⟨60,72,-2,1,1,1⟩,⟨64,47,-1,1,-2,0⟩,⟨64,72,-1,1,1,1⟩,⟨72,47,1,1,-2,0⟩,⟨72,60,1,1,-2,1⟩,⟨72,64,1,1,-1,1⟩,⟨72,85,1,1,1,2⟩,⟨72,89,1,1,2,2⟩,⟨85,72,1,2,1,1⟩,⟨89,72,2,2,1,1⟩] else
  if n == 14 then [⟨49,67,-2,0,-1,1⟩,⟨49,75,-2,0,1,1⟩,⟨63,75,-2,1,1,1⟩,⟨67,49,-1,1,-2,0⟩,⟨67,75,-1,1,1,1⟩,⟨75,49,1,1,-2,0⟩,⟨75,63,1,1,-2,1⟩,⟨75,67,1,1,-1,1⟩,⟨75,89,1,1,1,2⟩,⟨75,93,1,1,2,2⟩,⟨89,75,1,2,1,1⟩,⟨93,75,2,2,1,1⟩] else
  if n == 15 then [⟨51,70,-2,0,-1,1⟩,⟨51,78,-2,0,1,1⟩,⟨66,78,-2,1,1,1⟩,⟨70,51,-1,1,-2,0⟩,⟨70,78,-1,1,1,1⟩,⟨78,51,1,1,-2,0⟩,⟨78,66,1,1,-2,1⟩,⟨78,70,1,1,-1,1⟩,⟨78,93,1,1,1,2⟩,⟨78,97,1,1,2,2⟩,⟨93,78,1,2,1,1⟩,⟨97,78,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes5 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨82,73,-2,0,-1,1⟩,⟨82,83,-2,0,1,1⟩,⟨68,83,-2,1,1,1⟩,⟨73,82,-1,1,-2,0⟩,⟨73,83,-1,1,1,1⟩,⟨83,82,1,1,-2,0⟩,⟨83,68,1,1,-2,1⟩,⟨83,73,1,1,-1,1⟩,⟨83,69,1,1,1,2⟩,⟨83,74,1,1,2,2⟩,⟨69,83,1,2,1,1⟩,⟨74,83,2,2,1,1⟩] else
  if n == -13 then [⟨78,70,-2,0,-1,1⟩,⟨78,80,-2,0,1,1⟩,⟨65,80,-2,1,1,1⟩,⟨70,78,-1,1,-2,0⟩,⟨70,80,-1,1,1,1⟩,⟨80,78,1,1,-2,0⟩,⟨80,65,1,1,-2,1⟩,⟨80,70,1,1,-1,1⟩,⟨80,67,1,1,1,2⟩,⟨80,72,1,1,2,2⟩,⟨67,80,1,2,1,1⟩,⟨72,80,2,2,1,1⟩] else
  if n == -12 then [⟨74,67,-2,0,-1,1⟩,⟨74,77,-2,0,1,1⟩,⟨62,77,-2,1,1,1⟩,⟨67,74,-1,1,-2,0⟩,⟨67,77,-1,1,1,1⟩,⟨77,74,1,1,-2,0⟩,⟨77,62,1,1,-2,1⟩,⟨77,67,1,1,-1,1⟩,⟨77,65,1,1,1,2⟩,⟨77,70,1,1,2,2⟩,⟨65,77,1,2,1,1⟩,⟨70,77,2,2,1,1⟩] else
  if n == -11 then [⟨70,64,-2,0,-1,1⟩,⟨70,74,-2,0,1,1⟩,⟨59,74,-2,1,1,1⟩,⟨64,70,-1,1,-2,0⟩,⟨64,74,-1,1,1,1⟩,⟨74,70,1,1,-2,0⟩,⟨74,59,1,1,-2,1⟩,⟨74,64,1,1,-1,1⟩,⟨74,63,1,1,1,2⟩,⟨74,68,1,1,2,2⟩,⟨63,74,1,2,1,1⟩,⟨68,74,2,2,1,1⟩] else
  if n == -9 then [⟨62,58,-2,0,-1,1⟩,⟨62,68,-2,0,1,1⟩,⟨53,68,-2,1,1,1⟩,⟨58,62,-1,1,-2,0⟩,⟨58,68,-1,1,1,1⟩,⟨68,62,1,1,-2,0⟩,⟨68,53,1,1,-2,1⟩,⟨68,58,1,1,-1,1⟩,⟨68,59,1,1,1,2⟩,⟨68,64,1,1,2,2⟩,⟨59,68,1,2,1,1⟩,⟨64,68,2,2,1,1⟩] else
  if n == -8 then [⟨58,55,-2,0,-1,1⟩,⟨58,65,-2,0,1,1⟩,⟨50,65,-2,1,1,1⟩,⟨55,58,-1,1,-2,0⟩,⟨55,65,-1,1,1,1⟩,⟨65,58,1,1,-2,0⟩,⟨65,50,1,1,-2,1⟩,⟨65,55,1,1,-1,1⟩,⟨65,57,1,1,1,2⟩,⟨65,62,1,1,2,2⟩,⟨57,65,1,2,1,1⟩,⟨62,65,2,2,1,1⟩] else
  if n == -7 then [⟨54,52,-2,0,-1,1⟩,⟨54,62,-2,0,1,1⟩,⟨47,62,-2,1,1,1⟩,⟨52,54,-1,1,-2,0⟩,⟨52,62,-1,1,1,1⟩,⟨62,54,1,1,-2,0⟩,⟨62,47,1,1,-2,1⟩,⟨62,52,1,1,-1,1⟩,⟨62,55,1,1,1,2⟩,⟨62,60,1,1,2,2⟩,⟨55,62,1,2,1,1⟩,⟨60,62,2,2,1,1⟩] else
  if n == -6 then [⟨50,49,-2,0,-1,1⟩,⟨50,59,-2,0,1,1⟩,⟨44,59,-2,1,1,1⟩,⟨49,50,-1,1,-2,0⟩,⟨49,59,-1,1,1,1⟩,⟨59,50,1,1,-2,0⟩,⟨59,44,1,1,-2,1⟩,⟨59,49,1,1,-1,1⟩,⟨59,53,1,1,1,2⟩,⟨59,58,1,1,2,2⟩,⟨53,59,1,2,1,1⟩,⟨58,59,2,2,1,1⟩] else
  if n == -4 then [⟨42,43,-2,0,-1,1⟩,⟨42,53,-2,0,1,1⟩,⟨38,53,-2,1,1,1⟩,⟨43,42,-1,1,-2,0⟩,⟨43,53,-1,1,1,1⟩,⟨53,42,1,1,-2,0⟩,⟨53,38,1,1,-2,1⟩,⟨53,43,1,1,-1,1⟩,⟨53,49,1,1,1,2⟩,⟨53,54,1,1,2,2⟩,⟨49,53,1,2,1,1⟩,⟨54,53,2,2,1,1⟩] else
  if n == -3 then [⟨38,40,-2,0,-1,1⟩,⟨38,50,-2,0,1,1⟩,⟨35,50,-2,1,1,1⟩,⟨40,38,-1,1,-2,0⟩,⟨40,50,-1,1,1,1⟩,⟨50,38,1,1,-2,0⟩,⟨50,35,1,1,-2,1⟩,⟨50,40,1,1,-1,1⟩,⟨50,47,1,1,1,2⟩,⟨50,52,1,1,2,2⟩,⟨47,50,1,2,1,1⟩,⟨52,50,2,2,1,1⟩] else
  if n == -2 then [⟨34,37,-2,0,-1,1⟩,⟨34,47,-2,0,1,1⟩,⟨32,47,-2,1,1,1⟩,⟨43,45,1,3,1,2⟩,⟨37,34,-1,1,-2,0⟩,⟨37,47,-1,1,1,1⟩,⟨47,34,1,1,-2,0⟩,⟨47,32,1,1,-2,1⟩,⟨47,37,1,1,-1,1⟩,⟨47,45,1,1,1,2⟩,⟨47,50,1,1,2,2⟩,⟨45,43,1,2,1,3⟩,⟨45,47,1,2,1,1⟩,⟨50,47,2,2,1,1⟩] else
  if n == -1 then [⟨30,34,-2,0,-1,1⟩,⟨30,44,-2,0,1,1⟩,⟨29,44,-2,1,1,1⟩,⟨36,41,0,4,1,4⟩,⟨34,30,-1,1,-2,0⟩,⟨34,44,-1,1,1,1⟩,⟨42,43,1,3,1,2⟩,⟨41,36,1,4,0,4⟩,⟨44,30,1,1,-2,0⟩,⟨44,29,1,1,-2,1⟩,⟨44,34,1,1,-1,1⟩,⟨44,43,1,1,1,2⟩,⟨44,48,1,1,2,2⟩,⟨43,42,1,2,1,3⟩,⟨43,44,1,2,1,1⟩,⟨48,44,2,2,1,1⟩] else
  if n == 1 then [⟨28,34,-2,0,-1,1⟩,⟨28,44,-2,0,1,1⟩,⟨29,44,-2,1,1,1⟩,⟨34,28,-1,1,-2,0⟩,⟨34,44,-1,1,1,1⟩,⟨37,42,0,-1,1,-1⟩,⟨42,37,1,-1,0,-1⟩,⟨44,28,1,1,-2,0⟩,⟨44,29,1,1,-2,1⟩,⟨44,34,1,1,-1,1⟩,⟨44,45,1,1,1,2⟩,⟨44,50,1,1,2,2⟩,⟨45,44,1,2,1,1⟩,⟨50,44,2,2,1,1⟩] else
  if n == 2 then [⟨30,37,-2,0,-1,1⟩,⟨30,47,-2,0,1,1⟩,⟨32,47,-2,1,1,1⟩,⟨37,30,-1,1,-2,0⟩,⟨37,47,-1,1,1,1⟩,⟨47,30,1,1,-2,0⟩,⟨47,32,1,1,-2,1⟩,⟨47,37,1,1,-1,1⟩,⟨47,49,1,1,1,2⟩,⟨47,54,1,1,2,2⟩,⟨49,47,1,2,1,1⟩,⟨54,47,2,2,1,1⟩] else
  if n == 3 then [⟨32,40,-2,0,-1,1⟩,⟨32,50,-2,0,1,1⟩,⟨35,50,-2,1,1,1⟩,⟨40,32,-1,1,-2,0⟩,⟨40,50,-1,1,1,1⟩,⟨50,32,1,1,-2,0⟩,⟨50,35,1,1,-2,1⟩,⟨50,40,1,1,-1,1⟩,⟨50,53,1,1,1,2⟩,⟨50,58,1,1,2,2⟩,⟨53,50,1,2,1,1⟩,⟨58,50,2,2,1,1⟩] else
  if n == 4 then [⟨34,43,-2,0,-1,1⟩,⟨34,53,-2,0,1,1⟩,⟨38,53,-2,1,1,1⟩,⟨43,34,-1,1,-2,0⟩,⟨43,53,-1,1,1,1⟩,⟨53,34,1,1,-2,0⟩,⟨53,38,1,1,-2,1⟩,⟨53,43,1,1,-1,1⟩,⟨53,57,1,1,1,2⟩,⟨53,62,1,1,2,2⟩,⟨57,53,1,2,1,1⟩,⟨62,53,2,2,1,1⟩] else
  if n == 6 then [⟨38,49,-2,0,-1,1⟩,⟨38,59,-2,0,1,1⟩,⟨44,59,-2,1,1,1⟩,⟨49,38,-1,1,-2,0⟩,⟨49,59,-1,1,1,1⟩,⟨59,38,1,1,-2,0⟩,⟨59,44,1,1,-2,1⟩,⟨59,49,1,1,-1,1⟩,⟨59,65,1,1,1,2⟩,⟨59,70,1,1,2,2⟩,⟨65,59,1,2,1,1⟩,⟨70,59,2,2,1,1⟩] else
  if n == 7 then [⟨40,52,-2,0,-1,1⟩,⟨40,62,-2,0,1,1⟩,⟨47,62,-2,1,1,1⟩,⟨52,40,-1,1,-2,0⟩,⟨52,62,-1,1,1,1⟩,⟨62,40,1,1,-2,0⟩,⟨62,47,1,1,-2,1⟩,⟨62,52,1,1,-1,1⟩,⟨62,69,1,1,1,2⟩,⟨62,74,1,1,2,2⟩,⟨69,62,1,2,1,1⟩,⟨74,62,2,2,1,1⟩] else
  if n == 8 then [⟨42,55,-2,0,-1,1⟩,⟨42,65,-2,0,1,1⟩,⟨50,65,-2,1,1,1⟩,⟨55,42,-1,1,-2,0⟩,⟨55,65,-1,1,1,1⟩,⟨65,42,1,1,-2,0⟩,⟨65,50,1,1,-2,1⟩,⟨65,55,1,1,-1,1⟩,⟨65,73,1,1,1,2⟩,⟨65,78,1,1,2,2⟩,⟨73,65,1,2,1,1⟩,⟨78,65,2,2,1,1⟩] else
  if n == 9 then [⟨44,58,-2,0,-1,1⟩,⟨44,68,-2,0,1,1⟩,⟨53,68,-2,1,1,1⟩,⟨58,44,-1,1,-2,0⟩,⟨58,68,-1,1,1,1⟩,⟨68,44,1,1,-2,0⟩,⟨68,53,1,1,-2,1⟩,⟨68,58,1,1,-1,1⟩,⟨68,77,1,1,1,2⟩,⟨68,82,1,1,2,2⟩,⟨77,68,1,2,1,1⟩,⟨82,68,2,2,1,1⟩] else
  if n == 11 then [⟨48,64,-2,0,-1,1⟩,⟨48,74,-2,0,1,1⟩,⟨59,74,-2,1,1,1⟩,⟨64,48,-1,1,-2,0⟩,⟨64,74,-1,1,1,1⟩,⟨74,48,1,1,-2,0⟩,⟨74,59,1,1,-2,1⟩,⟨74,64,1,1,-1,1⟩,⟨74,85,1,1,1,2⟩,⟨74,90,1,1,2,2⟩,⟨85,74,1,2,1,1⟩,⟨90,74,2,2,1,1⟩] else
  if n == 12 then [⟨50,67,-2,0,-1,1⟩,⟨50,77,-2,0,1,1⟩,⟨62,77,-2,1,1,1⟩,⟨67,50,-1,1,-2,0⟩,⟨67,77,-1,1,1,1⟩,⟨77,50,1,1,-2,0⟩,⟨77,62,1,1,-2,1⟩,⟨77,67,1,1,-1,1⟩,⟨77,89,1,1,1,2⟩,⟨77,94,1,1,2,2⟩,⟨89,77,1,2,1,1⟩,⟨94,77,2,2,1,1⟩] else
  if n == 13 then [⟨52,70,-2,0,-1,1⟩,⟨52,80,-2,0,1,1⟩,⟨65,80,-2,1,1,1⟩,⟨70,52,-1,1,-2,0⟩,⟨70,80,-1,1,1,1⟩,⟨80,52,1,1,-2,0⟩,⟨80,65,1,1,-2,1⟩,⟨80,70,1,1,-1,1⟩,⟨80,93,1,1,1,2⟩,⟨80,98,1,1,2,2⟩,⟨93,80,1,2,1,1⟩,⟨98,80,2,2,1,1⟩] else
  if n == 14 then [⟨54,73,-2,0,-1,1⟩,⟨54,83,-2,0,1,1⟩,⟨68,83,-2,1,1,1⟩,⟨73,54,-1,1,-2,0⟩,⟨73,83,-1,1,1,1⟩,⟨83,54,1,1,-2,0⟩,⟨83,68,1,1,-2,1⟩,⟨83,73,1,1,-1,1⟩,⟨83,97,1,1,1,2⟩,⟨83,102,1,1,2,2⟩,⟨97,83,1,2,1,1⟩,⟨102,83,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes6 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨87,79,-2,0,-1,1⟩,⟨87,91,-2,0,1,1⟩,⟨73,91,-2,1,1,1⟩,⟨79,87,-1,1,-2,0⟩,⟨79,91,-1,1,1,1⟩,⟨91,87,1,1,-2,0⟩,⟨91,73,1,1,-2,1⟩,⟨91,79,1,1,-1,1⟩,⟨91,77,1,1,1,2⟩,⟨91,83,1,1,2,2⟩,⟨77,91,1,2,1,1⟩,⟨83,91,2,2,1,1⟩] else
  if n == -13 then [⟨83,76,-2,0,-1,1⟩,⟨83,88,-2,0,1,1⟩,⟨70,88,-2,1,1,1⟩,⟨76,83,-1,1,-2,0⟩,⟨76,88,-1,1,1,1⟩,⟨88,83,1,1,-2,0⟩,⟨88,70,1,1,-2,1⟩,⟨88,76,1,1,-1,1⟩,⟨88,75,1,1,1,2⟩,⟨88,81,1,1,2,2⟩,⟨75,88,1,2,1,1⟩,⟨81,88,2,2,1,1⟩] else
  if n == -11 then [⟨75,70,-2,0,-1,1⟩,⟨75,82,-2,0,1,1⟩,⟨64,82,-2,1,1,1⟩,⟨70,75,-1,1,-2,0⟩,⟨70,82,-1,1,1,1⟩,⟨82,75,1,1,-2,0⟩,⟨82,64,1,1,-2,1⟩,⟨82,70,1,1,-1,1⟩,⟨82,71,1,1,1,2⟩,⟨82,77,1,1,2,2⟩,⟨71,82,1,2,1,1⟩,⟨77,82,2,2,1,1⟩] else
  if n == -10 then [⟨69,97,1,2,4,1⟩,⟨69,93,1,2,5,2⟩,⟨69,79,1,2,1,1⟩,⟨75,91,2,2,3,1⟩,⟨75,81,2,2,3,2⟩,⟨75,71,2,2,3,3⟩,⟨75,87,2,2,4,2⟩,⟨75,79,2,2,1,1⟩,⟨65,71,2,3,3,3⟩,⟨91,75,3,1,2,2⟩,⟨91,81,3,1,3,2⟩,⟨81,75,3,2,2,2⟩,⟨81,91,3,2,3,1⟩,⟨81,71,3,2,3,3⟩,⟨81,79,3,2,1,1⟩,⟨71,75,3,3,2,2⟩,⟨71,65,3,3,2,3⟩,⟨71,81,3,3,3,2⟩,⟨71,87,3,3,4,2⟩,⟨71,67,3,3,-1,1⟩,⟨71,79,3,3,1,1⟩,⟨61,79,-2,1,1,1⟩,⟨97,69,4,1,1,2⟩,⟨87,75,4,2,2,2⟩,⟨87,71,4,2,3,3⟩,⟨67,71,-1,1,3,3⟩,⟨67,79,-1,1,1,1⟩,⟨93,69,5,2,1,2⟩,⟨79,69,1,1,1,2⟩,⟨79,75,1,1,2,2⟩,⟨79,81,1,1,3,2⟩,⟨79,71,1,1,3,3⟩,⟨79,61,1,1,-2,1⟩,⟨79,67,1,1,-1,1⟩] else
  if n == -7 then [⟨59,58,-2,0,-1,1⟩,⟨59,70,-2,0,1,1⟩,⟨52,70,-2,1,1,1⟩,⟨58,59,-1,1,-2,0⟩,⟨58,70,-1,1,1,1⟩,⟨70,59,1,1,-2,0⟩,⟨70,52,1,1,-2,1⟩,⟨70,58,1,1,-1,1⟩,⟨70,63,1,1,1,2⟩,⟨70,69,1,1,2,2⟩,⟨63,70,1,2,1,1⟩,⟨69,70,2,2,1,1⟩] else
  if n == -5 then [⟨51,52,-2,0,-1,1⟩,⟨51,64,-2,0,1,1⟩,⟨46,64,-2,1,1,1⟩,⟨52,51,-1,1,-2,0⟩,⟨52,64,-1,1,1,1⟩,⟨64,51,1,1,-2,0⟩,⟨64,46,1,1,-2,1⟩,⟨64,52,1,1,-1,1⟩,⟨64,59,1,1,1,2⟩,⟨64,65,1,1,2,2⟩,⟨59,64,1,2,1,1⟩,⟨65,64,2,2,1,1⟩] else
  if n == -1 then [⟨35,40,-2,0,-1,1⟩,⟨35,52,-2,0,1,1⟩,⟨34,52,-2,1,1,1⟩,⟨40,35,-1,1,-2,0⟩,⟨40,52,-1,1,1,1⟩,⟨52,35,1,1,-2,0⟩,⟨52,34,1,1,-2,1⟩,⟨52,40,1,1,-1,1⟩,⟨52,51,1,1,1,2⟩,⟨52,57,1,1,2,2⟩,⟨51,52,1,2,1,1⟩,⟨57,52,2,2,1,1⟩] else
  if n == 1 then [⟨33,40,-2,0,-1,1⟩,⟨33,52,-2,0,1,1⟩,⟨34,52,-2,1,1,1⟩,⟨40,33,-1,1,-2,0⟩,⟨40,52,-1,1,1,1⟩,⟨52,33,1,1,-2,0⟩,⟨52,34,1,1,-2,1⟩,⟨52,40,1,1,-1,1⟩,⟨52,53,1,1,1,2⟩,⟨52,59,1,1,2,2⟩,⟨53,52,1,2,1,1⟩,⟨59,52,2,2,1,1⟩] else
  if n == 5 then [⟨41,52,-2,0,-1,1⟩,⟨41,64,-2,0,1,1⟩,⟨46,64,-2,1,1,1⟩,⟨52,41,-1,1,-2,0⟩,⟨52,64,-1,1,1,1⟩,⟨64,41,1,1,-2,0⟩,⟨64,46,1,1,-2,1⟩,⟨64,52,1,1,-1,1⟩,⟨64,69,1,1,1,2⟩,⟨64,75,1,1,2,2⟩,⟨69,64,1,2,1,1⟩,⟨75,64,2,2,1,1⟩] else
  if n == 7 then [⟨45,58,-2,0,-1,1⟩,⟨45,70,-2,0,1,1⟩,⟨52,70,-2,1,1,1⟩,⟨58,45,-1,1,-2,0⟩,⟨58,70,-1,1,1,1⟩,⟨70,45,1,1,-2,0⟩,⟨70,52,1,1,-2,1⟩,⟨70,58,1,1,-1,1⟩,⟨70,77,1,1,1,2⟩,⟨70,83,1,1,2,2⟩,⟨77,70,1,2,1,1⟩,⟨83,70,2,2,1,1⟩] else
  if n == 8 then [⟨47,61,-2,0,-1,1⟩,⟨47,73,-2,0,1,1⟩,⟨55,63,2,-2,2,-1⟩,⟨55,73,2,-2,1,1⟩,⟨63,55,2,-1,2,-2⟩,⟨63,71,2,-1,2,0⟩,⟨63,61,2,-1,-1,1⟩,⟨63,69,2,-1,3,-1⟩,⟨71,63,2,0,2,-1⟩,⟨71,71,2,0,2,0⟩,⟨71,57,2,0,1,-1⟩,⟨61,47,-1,1,-2,0⟩,⟨61,63,-1,1,2,-1⟩,⟨61,69,-1,1,3,-1⟩,⟨61,73,-1,1,1,1⟩,⟨69,63,3,-1,2,-1⟩,⟨69,61,3,-1,-1,1⟩,⟨77,73,3,0,1,1⟩,⟨57,71,1,-1,2,0⟩,⟨73,47,1,1,-2,0⟩,⟨73,55,1,1,2,-2⟩,⟨73,61,1,1,-1,1⟩,⟨73,77,1,1,3,0⟩,⟨73,81,1,1,1,2⟩,⟨73,87,1,1,2,2⟩,⟨81,73,1,2,1,1⟩,⟨87,73,2,2,1,1⟩] else
  if n == 10 then [⟨51,67,-2,0,-1,1⟩,⟨51,79,-2,0,1,1⟩,⟨61,79,-2,1,1,1⟩,⟨81,75,3,0,2,0⟩,⟨67,51,-1,1,-2,0⟩,⟨67,79,-1,1,1,1⟩,⟨79,51,1,1,-2,0⟩,⟨79,61,1,1,-2,1⟩,⟨79,67,1,1,-1,1⟩,⟨79,89,1,1,1,2⟩,⟨79,95,1,1,2,2⟩,⟨89,79,1,2,1,1⟩,⟨75,81,2,0,3,0⟩,⟨95,79,2,2,1,1⟩] else
  if n == 11 then [⟨53,70,-2,0,-1,1⟩,⟨53,82,-2,0,1,1⟩,⟨64,82,-2,1,1,1⟩,⟨70,53,-1,1,-2,0⟩,⟨70,82,-1,1,1,1⟩,⟨82,53,1,1,-2,0⟩,⟨82,64,1,1,-2,1⟩,⟨82,70,1,1,-1,1⟩,⟨82,93,1,1,1,2⟩,⟨82,99,1,1,2,2⟩,⟨93,82,1,2,1,1⟩,⟨99,82,2,2,1,1⟩] else
  if n == 13 then [⟨57,76,-2,0,-1,1⟩,⟨57,88,-2,0,1,1⟩,⟨70,88,-2,1,1,1⟩,⟨76,57,-1,1,-2,0⟩,⟨76,88,-1,1,1,1⟩,⟨88,57,1,1,-2,0⟩,⟨88,70,1,1,-2,1⟩,⟨88,76,1,1,-1,1⟩,⟨88,101,1,1,1,2⟩,⟨88,107,1,1,2,2⟩,⟨101,88,1,2,1,1⟩,⟨107,88,2,2,1,1⟩] else
  if n == 14 then [⟨59,79,-2,0,-1,1⟩,⟨59,91,-2,0,1,1⟩,⟨73,91,-2,1,1,1⟩,⟨79,59,-1,1,-2,0⟩,⟨79,91,-1,1,1,1⟩,⟨91,59,1,1,-2,0⟩,⟨91,73,1,1,-2,1⟩,⟨91,79,1,1,-1,1⟩,⟨91,105,1,1,1,2⟩,⟨91,111,1,1,2,2⟩,⟨105,91,1,2,1,1⟩,⟨111,91,2,2,1,1⟩] else
  if n == 15 then [⟨70,82,2,-1,-1,1⟩,⟨61,82,-2,0,-1,1⟩,⟨61,94,-2,0,1,1⟩,⟨76,91,3,-1,3,0⟩,⟨76,82,3,-1,-1,1⟩,⟨76,94,3,-1,1,1⟩,⟨91,76,3,0,3,-1⟩,⟨91,82,3,0,-1,1⟩,⟨91,97,3,0,4,0⟩,⟨91,94,3,0,1,1⟩,⟨91,85,3,0,2,0⟩,⟨106,85,3,1,2,0⟩,⟨82,70,-1,1,2,-1⟩,⟨82,61,-1,1,-2,0⟩,⟨82,76,-1,1,3,-1⟩,⟨82,91,-1,1,3,0⟩,⟨82,97,-1,1,4,0⟩,⟨82,94,-1,1,1,1⟩,⟨97,91,4,0,3,0⟩,⟨97,82,4,0,-1,1⟩,⟨112,94,4,1,1,1⟩,⟨94,61,1,1,-2,0⟩,⟨94,76,1,1,3,-1⟩,⟨94,91,1,1,3,0⟩,⟨94,82,1,1,-1,1⟩,⟨94,112,1,1,4,1⟩,⟨94,109,1,1,1,2⟩,⟨94,115,1,1,2,2⟩,⟨109,94,1,2,1,1⟩,⟨85,91,2,0,3,0⟩,⟨85,106,2,0,3,1⟩,⟨115,94,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes7 (n : Int) : List Matrix.Quad :=
  if n == -13 then [⟨88,82,-2,0,-1,1⟩,⟨88,96,-2,0,1,1⟩,⟨75,96,-2,1,1,1⟩,⟨82,88,-1,1,-2,0⟩,⟨82,96,-1,1,1,1⟩,⟨96,88,1,1,-2,0⟩,⟨96,75,1,1,-2,1⟩,⟨96,82,1,1,-1,1⟩,⟨96,83,1,1,1,2⟩,⟨96,90,1,1,2,2⟩,⟨83,96,1,2,1,1⟩,⟨90,96,2,2,1,1⟩] else
  if n == -12 then [⟨84,79,-2,0,-1,1⟩,⟨84,93,-2,0,1,1⟩,⟨72,93,-2,1,1,1⟩,⟨79,84,-1,1,-2,0⟩,⟨79,93,-1,1,1,1⟩,⟨93,84,1,1,-2,0⟩,⟨93,72,1,1,-2,1⟩,⟨93,79,1,1,-1,1⟩,⟨93,81,1,1,1,2⟩,⟨93,88,1,1,2,2⟩,⟨81,93,1,2,1,1⟩,⟨88,93,2,2,1,1⟩] else
  if n == -11 then [⟨80,76,-2,0,-1,1⟩,⟨80,90,-2,0,1,1⟩,⟨69,90,-2,1,1,1⟩,⟨76,80,-1,1,-2,0⟩,⟨76,90,-1,1,1,1⟩,⟨90,80,1,1,-2,0⟩,⟨90,69,1,1,-2,1⟩,⟨90,76,1,1,-1,1⟩,⟨90,79,1,1,1,2⟩,⟨90,86,1,1,2,2⟩,⟨79,90,1,2,1,1⟩,⟨86,90,2,2,1,1⟩] else
  if n == -10 then [⟨76,73,-2,0,-1,1⟩,⟨76,87,-2,0,1,1⟩,⟨66,87,-2,1,1,1⟩,⟨73,76,-1,1,-2,0⟩,⟨73,87,-1,1,1,1⟩,⟨87,76,1,1,-2,0⟩,⟨87,66,1,1,-2,1⟩,⟨87,73,1,1,-1,1⟩,⟨87,77,1,1,1,2⟩,⟨87,84,1,1,2,2⟩,⟨77,87,1,2,1,1⟩,⟨84,87,2,2,1,1⟩] else
  if n == -9 then [⟨72,70,-2,0,-1,1⟩,⟨72,84,-2,0,1,1⟩,⟨63,84,-2,1,1,1⟩,⟨70,72,-1,1,-2,0⟩,⟨70,84,-1,1,1,1⟩,⟨84,72,1,1,-2,0⟩,⟨84,63,1,1,-2,1⟩,⟨84,70,1,1,-1,1⟩,⟨84,75,1,1,1,2⟩,⟨84,82,1,1,2,2⟩,⟨75,84,1,2,1,1⟩,⟨82,84,2,2,1,1⟩] else
  if n == -8 then [⟨68,67,-2,0,-1,1⟩,⟨68,81,-2,0,1,1⟩,⟨60,81,-2,1,1,1⟩,⟨67,68,-1,1,-2,0⟩,⟨67,81,-1,1,1,1⟩,⟨81,68,1,1,-2,0⟩,⟨81,60,1,1,-2,1⟩,⟨81,67,1,1,-1,1⟩,⟨81,73,1,1,1,2⟩,⟨81,80,1,1,2,2⟩,⟨73,81,1,2,1,1⟩,⟨80,81,2,2,1,1⟩] else
  if n == -6 then [⟨60,61,-2,0,-1,1⟩,⟨60,75,-2,0,1,1⟩,⟨54,75,-2,1,1,1⟩,⟨61,60,-1,1,-2,0⟩,⟨61,75,-1,1,1,1⟩,⟨75,60,1,1,-2,0⟩,⟨75,54,1,1,-2,1⟩,⟨75,61,1,1,-1,1⟩,⟨75,69,1,1,1,2⟩,⟨75,76,1,1,2,2⟩,⟨69,75,1,2,1,1⟩,⟨76,75,2,2,1,1⟩] else
  if n == -5 then [⟨56,58,-2,0,-1,1⟩,⟨56,72,-2,0,1,1⟩,⟨51,72,-2,1,1,1⟩,⟨58,56,-1,1,-2,0⟩,⟨58,72,-1,1,1,1⟩,⟨72,56,1,1,-2,0⟩,⟨72,51,1,1,-2,1⟩,⟨72,58,1,1,-1,1⟩,⟨72,67,1,1,1,2⟩,⟨72,74,1,1,2,2⟩,⟨67,72,1,2,1,1⟩,⟨74,72,2,2,1,1⟩] else
  if n == -4 then [⟨52,55,-2,0,-1,1⟩,⟨52,69,-2,0,1,1⟩,⟨48,69,-2,1,1,1⟩,⟨55,52,-1,1,-2,0⟩,⟨55,69,-1,1,1,1⟩,⟨69,52,1,1,-2,0⟩,⟨69,48,1,1,-2,1⟩,⟨69,55,1,1,-1,1⟩,⟨69,65,1,1,1,2⟩,⟨69,72,1,1,2,2⟩,⟨65,69,1,2,1,1⟩,⟨72,69,2,2,1,1⟩] else
  if n == -3 then [⟨48,52,-2,0,-1,1⟩,⟨48,66,-2,0,1,1⟩,⟨45,66,-2,1,1,1⟩,⟨52,48,-1,1,-2,0⟩,⟨52,66,-1,1,1,1⟩,⟨66,48,1,1,-2,0⟩,⟨66,45,1,1,-2,1⟩,⟨66,52,1,1,-1,1⟩,⟨66,63,1,1,1,2⟩,⟨66,70,1,1,2,2⟩,⟨63,66,1,2,1,1⟩,⟨70,66,2,2,1,1⟩] else
  if n == -2 then [⟨44,49,-2,0,-1,1⟩,⟨44,63,-2,0,1,1⟩,⟨42,63,-2,1,1,1⟩,⟨49,44,-1,1,-2,0⟩,⟨49,63,-1,1,1,1⟩,⟨63,44,1,1,-2,0⟩,⟨63,42,1,1,-2,1⟩,⟨63,49,1,1,-1,1⟩,⟨63,61,1,1,1,2⟩,⟨63,68,1,1,2,2⟩,⟨61,63,1,2,1,1⟩,⟨68,63,2,2,1,1⟩] else
  if n == -1 then [⟨40,46,-2,0,-1,1⟩,⟨40,60,-2,0,1,1⟩,⟨39,60,-2,1,1,1⟩,⟨46,40,-1,1,-2,0⟩,⟨46,60,-1,1,1,1⟩,⟨60,40,1,1,-2,0⟩,⟨60,39,1,1,-2,1⟩,⟨60,46,1,1,-1,1⟩,⟨60,59,1,1,1,2⟩,⟨60,66,1,1,2,2⟩,⟨59,60,1,2,1,1⟩,⟨66,60,2,2,1,1⟩] else
  if n == 1 then [⟨38,46,-2,0,-1,1⟩,⟨38,60,-2,0,1,1⟩,⟨39,60,-2,1,1,1⟩,⟨46,38,-1,1,-2,0⟩,⟨46,60,-1,1,1,1⟩,⟨60,38,1,1,-2,0⟩,⟨60,39,1,1,-2,1⟩,⟨60,46,1,1,-1,1⟩,⟨60,61,1,1,1,2⟩,⟨60,68,1,1,2,2⟩,⟨61,60,1,2,1,1⟩,⟨68,60,2,2,1,1⟩] else
  if n == 2 then [⟨40,49,-2,0,-1,1⟩,⟨40,63,-2,0,1,1⟩,⟨42,63,-2,1,1,1⟩,⟨49,40,-1,1,-2,0⟩,⟨49,63,-1,1,1,1⟩,⟨63,40,1,1,-2,0⟩,⟨63,42,1,1,-2,1⟩,⟨63,49,1,1,-1,1⟩,⟨63,65,1,1,1,2⟩,⟨63,72,1,1,2,2⟩,⟨65,63,1,2,1,1⟩,⟨72,63,2,2,1,1⟩] else
  if n == 3 then [⟨42,52,-2,0,-1,1⟩,⟨42,66,-2,0,1,1⟩,⟨45,66,-2,1,1,1⟩,⟨52,42,-1,1,-2,0⟩,⟨52,66,-1,1,1,1⟩,⟨66,42,1,1,-2,0⟩,⟨66,45,1,1,-2,1⟩,⟨66,52,1,1,-1,1⟩,⟨66,69,1,1,1,2⟩,⟨66,76,1,1,2,2⟩,⟨69,66,1,2,1,1⟩,⟨76,66,2,2,1,1⟩] else
  if n == 4 then [⟨44,55,-2,0,-1,1⟩,⟨44,69,-2,0,1,1⟩,⟨48,69,-2,1,1,1⟩,⟨55,44,-1,1,-2,0⟩,⟨55,69,-1,1,1,1⟩,⟨69,44,1,1,-2,0⟩,⟨69,48,1,1,-2,1⟩,⟨69,55,1,1,-1,1⟩,⟨69,73,1,1,1,2⟩,⟨69,80,1,1,2,2⟩,⟨73,69,1,2,1,1⟩,⟨80,69,2,2,1,1⟩] else
  if n == 5 then [⟨46,58,-2,0,-1,1⟩,⟨46,72,-2,0,1,1⟩,⟨51,72,-2,1,1,1⟩,⟨58,46,-1,1,-2,0⟩,⟨58,72,-1,1,1,1⟩,⟨72,46,1,1,-2,0⟩,⟨72,51,1,1,-2,1⟩,⟨72,58,1,1,-1,1⟩,⟨72,77,1,1,1,2⟩,⟨72,84,1,1,2,2⟩,⟨77,72,1,2,1,1⟩,⟨84,72,2,2,1,1⟩] else
  if n == 6 then [⟨48,61,-2,0,-1,1⟩,⟨48,75,-2,0,1,1⟩,⟨54,75,-2,1,1,1⟩,⟨61,48,-1,1,-2,0⟩,⟨61,75,-1,1,1,1⟩,⟨75,48,1,1,-2,0⟩,⟨75,54,1,1,-2,1⟩,⟨75,61,1,1,-1,1⟩,⟨75,81,1,1,1,2⟩,⟨75,88,1,1,2,2⟩,⟨81,75,1,2,1,1⟩,⟨88,75,2,2,1,1⟩] else
  if n == 8 then [⟨52,67,-2,0,-1,1⟩,⟨52,81,-2,0,1,1⟩,⟨60,81,-2,1,1,1⟩,⟨67,52,-1,1,-2,0⟩,⟨67,81,-1,1,1,1⟩,⟨81,52,1,1,-2,0⟩,⟨81,60,1,1,-2,1⟩,⟨81,67,1,1,-1,1⟩,⟨81,89,1,1,1,2⟩,⟨81,96,1,1,2,2⟩,⟨89,81,1,2,1,1⟩,⟨96,81,2,2,1,1⟩] else
  if n == 9 then [⟨54,70,-2,0,-1,1⟩,⟨54,84,-2,0,1,1⟩,⟨63,84,-2,1,1,1⟩,⟨70,54,-1,1,-2,0⟩,⟨70,84,-1,1,1,1⟩,⟨84,54,1,1,-2,0⟩,⟨84,63,1,1,-2,1⟩,⟨84,70,1,1,-1,1⟩,⟨84,93,1,1,1,2⟩,⟨84,100,1,1,2,2⟩,⟨93,84,1,2,1,1⟩,⟨100,84,2,2,1,1⟩] else
  if n == 10 then [⟨56,73,-2,0,-1,1⟩,⟨56,87,-2,0,1,1⟩,⟨66,87,-2,1,1,1⟩,⟨73,56,-1,1,-2,0⟩,⟨73,87,-1,1,1,1⟩,⟨87,56,1,1,-2,0⟩,⟨87,66,1,1,-2,1⟩,⟨87,73,1,1,-1,1⟩,⟨87,97,1,1,1,2⟩,⟨87,104,1,1,2,2⟩,⟨97,87,1,2,1,1⟩,⟨104,87,2,2,1,1⟩] else
  if n == 11 then [⟨58,76,-2,0,-1,1⟩,⟨58,90,-2,0,1,1⟩,⟨69,90,-2,1,1,1⟩,⟨76,58,-1,1,-2,0⟩,⟨76,90,-1,1,1,1⟩,⟨90,58,1,1,-2,0⟩,⟨90,69,1,1,-2,1⟩,⟨90,76,1,1,-1,1⟩,⟨90,101,1,1,1,2⟩,⟨90,108,1,1,2,2⟩,⟨101,90,1,2,1,1⟩,⟨108,90,2,2,1,1⟩] else
  if n == 12 then [⟨60,79,-2,0,-1,1⟩,⟨60,93,-2,0,1,1⟩,⟨72,93,-2,1,1,1⟩,⟨79,60,-1,1,-2,0⟩,⟨79,93,-1,1,1,1⟩,⟨93,60,1,1,-2,0⟩,⟨93,72,1,1,-2,1⟩,⟨93,79,1,1,-1,1⟩,⟨93,105,1,1,1,2⟩,⟨93,112,1,1,2,2⟩,⟨105,93,1,2,1,1⟩,⟨112,93,2,2,1,1⟩] else
  if n == 13 then [⟨62,82,-2,0,-1,1⟩,⟨62,96,-2,0,1,1⟩,⟨75,96,-2,1,1,1⟩,⟨82,62,-1,1,-2,0⟩,⟨82,96,-1,1,1,1⟩,⟨96,62,1,1,-2,0⟩,⟨96,75,1,1,-2,1⟩,⟨96,82,1,1,-1,1⟩,⟨96,109,1,1,1,2⟩,⟨96,116,1,1,2,2⟩,⟨109,96,1,2,1,1⟩,⟨116,96,2,2,1,1⟩] else
  if n == 15 then [⟨66,88,-2,0,-1,1⟩,⟨66,102,-2,0,1,1⟩,⟨81,102,-2,1,1,1⟩,⟨88,66,-1,1,-2,0⟩,⟨88,102,-1,1,1,1⟩,⟨102,66,1,1,-2,0⟩,⟨102,81,1,1,-2,1⟩,⟨102,88,1,1,-1,1⟩,⟨102,117,1,1,1,2⟩,⟨102,124,1,1,2,2⟩,⟨117,102,1,2,1,1⟩,⟨124,102,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes8 (n : Int) : List Matrix.Quad :=
  if n == -14 then [⟨97,91,-2,0,-1,1⟩,⟨97,107,-2,0,1,1⟩,⟨83,107,-2,1,1,1⟩,⟨91,97,-1,1,-2,0⟩,⟨91,107,-1,1,1,1⟩,⟨107,97,1,1,-2,0⟩,⟨107,83,1,1,-2,1⟩,⟨107,91,1,1,-1,1⟩,⟨107,93,1,1,1,2⟩,⟨107,101,1,1,2,2⟩,⟨93,107,1,2,1,1⟩,⟨101,107,2,2,1,1⟩] else
  if n == -13 then [⟨93,88,-2,0,-1,1⟩,⟨93,104,-2,0,1,1⟩,⟨80,104,-2,1,1,1⟩,⟨88,93,-1,1,-2,0⟩,⟨88,104,-1,1,1,1⟩,⟨104,93,1,1,-2,0⟩,⟨104,80,1,1,-2,1⟩,⟨104,88,1,1,-1,1⟩,⟨104,91,1,1,1,2⟩,⟨104,99,1,1,2,2⟩,⟨91,104,1,2,1,1⟩,⟨99,104,2,2,1,1⟩] else
  if n == -11 then [⟨85,82,-2,0,-1,1⟩,⟨85,98,-2,0,1,1⟩,⟨74,98,-2,1,1,1⟩,⟨82,85,-1,1,-2,0⟩,⟨82,98,-1,1,1,1⟩,⟨98,85,1,1,-2,0⟩,⟨98,74,1,1,-2,1⟩,⟨98,82,1,1,-1,1⟩,⟨98,87,1,1,1,2⟩,⟨98,95,1,1,2,2⟩,⟨87,98,1,2,1,1⟩,⟨95,98,2,2,1,1⟩] else
  if n == -10 then [⟨81,79,-2,0,-1,1⟩,⟨81,95,-2,0,1,1⟩,⟨71,95,-2,1,1,1⟩,⟨79,81,-1,1,-2,0⟩,⟨79,95,-1,1,1,1⟩,⟨95,81,1,1,-2,0⟩,⟨95,71,1,1,-2,1⟩,⟨95,79,1,1,-1,1⟩,⟨95,85,1,1,1,2⟩,⟨95,93,1,1,2,2⟩,⟨85,95,1,2,1,1⟩,⟨93,95,2,2,1,1⟩] else
  if n == -9 then [⟨77,76,-2,0,-1,1⟩,⟨77,92,-2,0,1,1⟩,⟨68,92,-2,1,1,1⟩,⟨76,77,-1,1,-2,0⟩,⟨76,92,-1,1,1,1⟩,⟨92,77,1,1,-2,0⟩,⟨92,68,1,1,-2,1⟩,⟨92,76,1,1,-1,1⟩,⟨92,83,1,1,1,2⟩,⟨92,91,1,1,2,2⟩,⟨83,92,1,2,1,1⟩,⟨91,92,2,2,1,1⟩] else
  if n == -7 then [⟨69,70,-2,0,-1,1⟩,⟨69,86,-2,0,1,1⟩,⟨62,86,-2,1,1,1⟩,⟨70,69,-1,1,-2,0⟩,⟨70,86,-1,1,1,1⟩,⟨86,69,1,1,-2,0⟩,⟨86,62,1,1,-2,1⟩,⟨86,70,1,1,-1,1⟩,⟨86,79,1,1,1,2⟩,⟨86,87,1,1,2,2⟩,⟨79,86,1,2,1,1⟩,⟨87,86,2,2,1,1⟩] else
  if n == -6 then [⟨63,83,0,3,1,1⟩,⟨77,85,1,2,2,2⟩,⟨77,93,1,2,3,2⟩,⟨77,87,1,2,3,3⟩,⟨77,83,1,2,1,1⟩,⟨71,85,1,3,2,2⟩,⟨71,79,1,3,2,3⟩,⟨71,83,1,3,1,1⟩,⟨65,79,1,4,2,3⟩,⟨65,67,1,4,-1,1⟩,⟨65,83,1,4,1,1⟩,⟨59,83,-2,1,1,1⟩,⟨85,77,2,2,1,2⟩,⟨85,71,2,2,1,3⟩,⟨85,79,2,2,2,3⟩,⟨85,83,2,2,1,1⟩,⟨79,71,2,3,1,3⟩,⟨79,65,2,3,1,4⟩,⟨79,85,2,3,2,2⟩,⟨79,87,2,3,3,3⟩,⟨67,65,-1,1,1,4⟩,⟨67,83,-1,1,1,1⟩,⟨93,77,3,2,1,2⟩,⟨87,77,3,3,1,2⟩,⟨87,79,3,3,2,3⟩,⟨83,63,1,1,0,3⟩,⟨83,77,1,1,1,2⟩,⟨83,71,1,1,1,3⟩,⟨83,65,1,1,1,4⟩,⟨83,59,1,1,-2,1⟩,⟨83,85,1,1,2,2⟩,⟨83,67,1,1,-1,1⟩] else
  if n == -5 then [⟨61,64,-2,0,-1,1⟩,⟨61,80,-2,0,1,1⟩,⟨56,80,-2,1,1,1⟩,⟨64,61,-1,1,-2,0⟩,⟨64,80,-1,1,1,1⟩,⟨80,61,1,1,-2,0⟩,⟨80,56,1,1,-2,1⟩,⟨80,64,1,1,-1,1⟩,⟨80,75,1,1,1,2⟩,⟨80,83,1,1,2,2⟩,⟨75,80,1,2,1,1⟩,⟨83,80,2,2,1,1⟩] else
  if n == -3 then [⟨53,58,-2,0,-1,1⟩,⟨53,74,-2,0,1,1⟩,⟨50,74,-2,1,1,1⟩,⟨58,53,-1,1,-2,0⟩,⟨58,74,-1,1,1,1⟩,⟨74,53,1,1,-2,0⟩,⟨74,50,1,1,-2,1⟩,⟨74,58,1,1,-1,1⟩,⟨74,71,1,1,1,2⟩,⟨74,79,1,1,2,2⟩,⟨71,74,1,2,1,1⟩,⟨79,74,2,2,1,1⟩] else
  if n == -1 then [⟨45,52,-2,0,-1,1⟩,⟨45,68,-2,0,1,1⟩,⟨44,68,-2,1,1,1⟩,⟨52,45,-1,1,-2,0⟩,⟨52,68,-1,1,1,1⟩,⟨68,45,1,1,-2,0⟩,⟨68,44,1,1,-2,1⟩,⟨68,52,1,1,-1,1⟩,⟨68,67,1,1,1,2⟩,⟨68,75,1,1,2,2⟩,⟨67,68,1,2,1,1⟩,⟨75,68,2,2,1,1⟩] else
  if n == 1 then [⟨43,52,-2,0,-1,1⟩,⟨43,68,-2,0,1,1⟩,⟨44,68,-2,1,1,1⟩,⟨52,43,-1,1,-2,0⟩,⟨52,68,-1,1,1,1⟩,⟨68,43,1,1,-2,0⟩,⟨68,44,1,1,-2,1⟩,⟨68,52,1,1,-1,1⟩,⟨68,69,1,1,1,2⟩,⟨68,77,1,1,2,2⟩,⟨69,68,1,2,1,1⟩,⟨77,68,2,2,1,1⟩] else
  if n == 3 then [⟨47,58,-2,0,-1,1⟩,⟨47,74,-2,0,1,1⟩,⟨50,74,-2,1,1,1⟩,⟨58,47,-1,1,-2,0⟩,⟨58,74,-1,1,1,1⟩,⟨74,47,1,1,-2,0⟩,⟨74,50,1,1,-2,1⟩,⟨74,58,1,1,-1,1⟩,⟨74,77,1,1,1,2⟩,⟨74,85,1,1,2,2⟩,⟨77,74,1,2,1,1⟩,⟨85,74,2,2,1,1⟩] else
  if n == 5 then [⟨51,64,-2,0,-1,1⟩,⟨51,80,-2,0,1,1⟩,⟨56,80,-2,1,1,1⟩,⟨64,51,-1,1,-2,0⟩,⟨64,80,-1,1,1,1⟩,⟨80,51,1,1,-2,0⟩,⟨80,56,1,1,-2,1⟩,⟨80,64,1,1,-1,1⟩,⟨80,85,1,1,1,2⟩,⟨80,93,1,1,2,2⟩,⟨85,80,1,2,1,1⟩,⟨93,80,2,2,1,1⟩] else
  if n == 6 then [⟨53,67,-2,0,-1,1⟩,⟨53,83,-2,0,1,1⟩,⟨59,83,-2,1,1,1⟩,⟨65,73,1,-2,2,-2⟩,⟨71,85,1,-1,2,0⟩,⟨67,53,-1,1,-2,0⟩,⟨67,83,-1,1,1,1⟩,⟨73,65,2,-2,1,-2⟩,⟨85,71,2,0,1,-1⟩,⟨83,53,1,1,-2,0⟩,⟨83,59,1,1,-2,1⟩,⟨83,67,1,1,-1,1⟩,⟨83,89,1,1,1,2⟩,⟨83,97,1,1,2,2⟩,⟨89,83,1,2,1,1⟩,⟨97,83,2,2,1,1⟩] else
  if n == 7 then [⟨55,70,-2,0,-1,1⟩,⟨55,86,-2,0,1,1⟩,⟨62,86,-2,1,1,1⟩,⟨70,55,-1,1,-2,0⟩,⟨70,86,-1,1,1,1⟩,⟨86,55,1,1,-2,0⟩,⟨86,62,1,1,-2,1⟩,⟨86,70,1,1,-1,1⟩,⟨86,93,1,1,1,2⟩,⟨86,101,1,1,2,2⟩,⟨93,86,1,2,1,1⟩,⟨101,86,2,2,1,1⟩] else
  if n == 9 then [⟨59,76,-2,0,-1,1⟩,⟨59,92,-2,0,1,1⟩,⟨68,92,-2,1,1,1⟩,⟨76,59,-1,1,-2,0⟩,⟨76,92,-1,1,1,1⟩,⟨92,59,1,1,-2,0⟩,⟨92,68,1,1,-2,1⟩,⟨92,76,1,1,-1,1⟩,⟨92,101,1,1,1,2⟩,⟨92,109,1,1,2,2⟩,⟨101,92,1,2,1,1⟩,⟨109,92,2,2,1,1⟩] else
  if n == 10 then [⟨61,79,-2,0,-1,1⟩,⟨61,95,-2,0,1,1⟩,⟨71,95,-2,1,1,1⟩,⟨79,61,-1,1,-2,0⟩,⟨79,95,-1,1,1,1⟩,⟨95,61,1,1,-2,0⟩,⟨95,71,1,1,-2,1⟩,⟨95,79,1,1,-1,1⟩,⟨95,105,1,1,1,2⟩,⟨95,113,1,1,2,2⟩,⟨105,95,1,2,1,1⟩,⟨113,95,2,2,1,1⟩] else
  if n == 11 then [⟨63,82,-2,0,-1,1⟩,⟨63,98,-2,0,1,1⟩,⟨74,98,-2,1,1,1⟩,⟨82,63,-1,1,-2,0⟩,⟨82,98,-1,1,1,1⟩,⟨98,63,1,1,-2,0⟩,⟨98,74,1,1,-2,1⟩,⟨98,82,1,1,-1,1⟩,⟨98,109,1,1,1,2⟩,⟨98,117,1,1,2,2⟩,⟨109,98,1,2,1,1⟩,⟨117,98,2,2,1,1⟩] else
  if n == 13 then [⟨67,88,-2,0,-1,1⟩,⟨67,104,-2,0,1,1⟩,⟨80,104,-2,1,1,1⟩,⟨88,67,-1,1,-2,0⟩,⟨88,104,-1,1,1,1⟩,⟨104,67,1,1,-2,0⟩,⟨104,80,1,1,-2,1⟩,⟨104,88,1,1,-1,1⟩,⟨104,117,1,1,1,2⟩,⟨104,125,1,1,2,2⟩,⟨117,104,1,2,1,1⟩,⟨125,104,2,2,1,1⟩] else
  if n == 14 then [⟨69,91,-2,0,-1,1⟩,⟨69,107,-2,0,1,1⟩,⟨83,107,-2,1,1,1⟩,⟨91,69,-1,1,-2,0⟩,⟨91,107,-1,1,1,1⟩,⟨107,69,1,1,-2,0⟩,⟨107,83,1,1,-2,1⟩,⟨107,91,1,1,-1,1⟩,⟨107,121,1,1,1,2⟩,⟨107,129,1,1,2,2⟩,⟨121,107,1,2,1,1⟩,⟨129,107,2,2,1,1⟩] else
  if n == 15 then [⟨71,94,-2,0,-1,1⟩,⟨71,110,-2,0,1,1⟩,⟨86,110,-2,1,1,1⟩,⟨94,71,-1,1,-2,0⟩,⟨94,110,-1,1,1,1⟩,⟨110,71,1,1,-2,0⟩,⟨110,86,1,1,-2,1⟩,⟨110,94,1,1,-1,1⟩,⟨110,125,1,1,1,2⟩,⟨110,133,1,1,2,2⟩,⟨125,110,1,2,1,1⟩,⟨133,110,2,2,1,1⟩] else
  []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def holes (d n : Int) : List Matrix.Quad :=
  if d == 1 then holes1 n else
  if d == 2 then holes2 n else
  if d == 3 then holes3 n else
  if d == 4 then holes4 n else
  if d == 5 then holes5 n else
  if d == 6 then holes6 n else
  if d == 7 then holes7 n else
  if d == 8 then holes8 n else
  []

end Second.P58
end

-- SecondTierP58Board01
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part0 : ∀ n ∈ ([-14, -13] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part1 : ∀ n ∈ ([-12, -11] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part2 : ∀ n ∈ ([-10, -9] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part3 : ∀ n ∈ ([-8, -7] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part4 : ∀ n ∈ ([-6, -5, -4, -3, -2, -1, 0, 1, 2] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part5 : ∀ n ∈ ([3, 4] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part6 : ∀ n ∈ ([5] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part7 : ∀ n ∈ ([6, 7] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part8 : ∀ n ∈ ([8, 9] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part9 : ∀ n ∈ ([10, 11] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part10 : ∀ n ∈ ([12, 13] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row1part11 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 1 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Board02
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part0 : ∀ n ∈ ([-14, -13] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part1 : ∀ n ∈ ([-12] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part2 : ∀ n ∈ ([-11, -10, -9, -8] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part3 : ∀ n ∈ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part4 : ∀ n ∈ ([5, 6] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part5 : ∀ n ∈ ([7, 8, 9] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part6 : ∀ n ∈ ([10] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part7 : ∀ n ∈ ([11, 12] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row2part8 : ∀ n ∈ ([13, 14, 15] : List Int), panel.halfTest holes 2 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Board03
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part0 : ∀ n ∈ ([-14, -13, -12] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part1 : ∀ n ∈ ([-11, -10, -9] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part2 : ∀ n ∈ ([-8, -7, -6] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part3 : ∀ n ∈ ([-5, -4, -3] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part4 : ∀ n ∈ ([-2, -1, 0, 1, 2, 3, 4] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part5 : ∀ n ∈ ([5, 6, 7] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part6 : ∀ n ∈ ([8, 9, 10] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part7 : ∀ n ∈ ([11, 12, 13] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row3part8 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 3 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Board04
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part0 : ∀ n ∈ ([-14] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part1 : ∀ n ∈ ([-13, -12, -11, -10] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part2 : ∀ n ∈ ([-9, -8, -7, -6] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part3 : ∀ n ∈ ([-5, -4] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part4 : ∀ n ∈ ([-3, -2, -1, 0, 1, 2] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part5 : ∀ n ∈ ([3, 4, 5, 6] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part6 : ∀ n ∈ ([7, 8, 9] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part7 : ∀ n ∈ ([10] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part8 : ∀ n ∈ ([11, 12, 13] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row4part9 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 4 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Board05
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part0 : ∀ n ∈ ([-14, -13] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part1 : ∀ n ∈ ([-12, -11, -10] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part2 : ∀ n ∈ ([-9, -8] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part3 : ∀ n ∈ ([-7, -6, -5] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part4 : ∀ n ∈ ([-4, -3] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part5 : ∀ n ∈ ([-2, -1, 0] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part6 : ∀ n ∈ ([1, 2] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part7 : ∀ n ∈ ([3, 4, 5] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part8 : ∀ n ∈ ([6, 7] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part9 : ∀ n ∈ ([8, 9, 10] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part10 : ∀ n ∈ ([11, 12] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row5part11 : ∀ n ∈ ([13, 14, 15] : List Int), panel.halfTest holes 5 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Board06
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part0 : ∀ n ∈ ([-14, -13] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part1 : ∀ n ∈ ([-12, -11] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part2 : ∀ n ∈ ([-10] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part3 : ∀ n ∈ ([-9, -8, -7, -6] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part4 : ∀ n ∈ ([-5, -4, -3, -2, -1, 0] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part5 : ∀ n ∈ ([1, 2, 3, 4, 5, 6] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part6 : ∀ n ∈ ([7] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part7 : ∀ n ∈ ([8, 9] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part8 : ∀ n ∈ ([10, 11] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part9 : ∀ n ∈ ([12, 13] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row6part10 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 6 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Board07
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part0 : ∀ n ∈ ([-14, -13] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part1 : ∀ n ∈ ([-12, -11] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part2 : ∀ n ∈ ([-10, -9] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part3 : ∀ n ∈ ([-8, -7, -6] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part4 : ∀ n ∈ ([-5, -4] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part5 : ∀ n ∈ ([-3, -2] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part6 : ∀ n ∈ ([-1, 0, 1] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part7 : ∀ n ∈ ([2, 3] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part8 : ∀ n ∈ ([4, 5] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part9 : ∀ n ∈ ([6, 7, 8] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part10 : ∀ n ∈ ([9, 10] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part11 : ∀ n ∈ ([11, 12] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row7part12 : ∀ n ∈ ([13, 14, 15] : List Int), panel.halfTest holes 7 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Board08
section
namespace Second.P58

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part0 : ∀ n ∈ ([-14] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part1 : ∀ n ∈ ([-13, -12] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part2 : ∀ n ∈ ([-11, -10] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part3 : ∀ n ∈ ([-9, -8] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part4 : ∀ n ∈ ([-7] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part5 : ∀ n ∈ ([-6] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part6 : ∀ n ∈ ([-5, -4, -3, -2] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part7 : ∀ n ∈ ([-1, 0, 1, 2] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part8 : ∀ n ∈ ([3, 4, 5] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part9 : ∀ n ∈ ([6, 7] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part10 : ∀ n ∈ ([8, 9] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part11 : ∀ n ∈ ([10, 11] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part12 : ∀ n ∈ ([12, 13] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem row8part13 : ∀ n ∈ ([14, 15] : List Int), panel.halfTest holes 8 n = true := by decide +kernel

end Second.P58
end

-- SecondTierP58Result
section
namespace Second.P58
open AP.Panel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem all_rows : ∀ d ∈ dens, ∀ n ∈ nums, panel.test holes d n = true ∨ panel.halfTest holes d n = true := by
  intro d hd
  simp only [dens,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro n hn
    change n ∈ ([-14, -13] ++ ([-12, -11] ++ ([-10, -9] ++ ([-8, -7] ++ ([-6, -5, -4, -3, -2, -1, 0, 1, 2] ++ ([3, 4] ++ ([5] ++ ([6, 7] ++ ([8, 9] ++ ([10, 11] ++ ([12, 13] ++ ([14, 15])))))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row1part0 n mem)
    · exact .inr (row1part1 n mem)
    · exact .inr (row1part2 n mem)
    · exact .inr (row1part3 n mem)
    · exact .inr (row1part4 n mem)
    · exact .inr (row1part5 n mem)
    · exact .inr (row1part6 n mem)
    · exact .inr (row1part7 n mem)
    · exact .inr (row1part8 n mem)
    · exact .inr (row1part9 n mem)
    · exact .inr (row1part10 n mem)
    · exact .inr (row1part11 n mem)
  · intro n hn
    change n ∈ ([-14, -13] ++ ([-12] ++ ([-11, -10, -9, -8] ++ ([-7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4] ++ ([5, 6] ++ ([7, 8, 9] ++ ([10] ++ ([11, 12] ++ ([13, 14, 15]))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row2part0 n mem)
    · exact .inr (row2part1 n mem)
    · exact .inr (row2part2 n mem)
    · exact .inr (row2part3 n mem)
    · exact .inr (row2part4 n mem)
    · exact .inr (row2part5 n mem)
    · exact .inr (row2part6 n mem)
    · exact .inr (row2part7 n mem)
    · exact .inr (row2part8 n mem)
  · intro n hn
    change n ∈ ([-14, -13, -12] ++ ([-11, -10, -9] ++ ([-8, -7, -6] ++ ([-5, -4, -3] ++ ([-2, -1, 0, 1, 2, 3, 4] ++ ([5, 6, 7] ++ ([8, 9, 10] ++ ([11, 12, 13] ++ ([14, 15]))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row3part0 n mem)
    · exact .inr (row3part1 n mem)
    · exact .inr (row3part2 n mem)
    · exact .inr (row3part3 n mem)
    · exact .inr (row3part4 n mem)
    · exact .inr (row3part5 n mem)
    · exact .inr (row3part6 n mem)
    · exact .inr (row3part7 n mem)
    · exact .inr (row3part8 n mem)
  · intro n hn
    change n ∈ ([-14] ++ ([-13, -12, -11, -10] ++ ([-9, -8, -7, -6] ++ ([-5, -4] ++ ([-3, -2, -1, 0, 1, 2] ++ ([3, 4, 5, 6] ++ ([7, 8, 9] ++ ([10] ++ ([11, 12, 13] ++ ([14, 15])))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row4part0 n mem)
    · exact .inr (row4part1 n mem)
    · exact .inr (row4part2 n mem)
    · exact .inr (row4part3 n mem)
    · exact .inr (row4part4 n mem)
    · exact .inr (row4part5 n mem)
    · exact .inr (row4part6 n mem)
    · exact .inr (row4part7 n mem)
    · exact .inr (row4part8 n mem)
    · exact .inr (row4part9 n mem)
  · intro n hn
    change n ∈ ([-14, -13] ++ ([-12, -11, -10] ++ ([-9, -8] ++ ([-7, -6, -5] ++ ([-4, -3] ++ ([-2, -1, 0] ++ ([1, 2] ++ ([3, 4, 5] ++ ([6, 7] ++ ([8, 9, 10] ++ ([11, 12] ++ ([13, 14, 15])))))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row5part0 n mem)
    · exact .inr (row5part1 n mem)
    · exact .inr (row5part2 n mem)
    · exact .inr (row5part3 n mem)
    · exact .inr (row5part4 n mem)
    · exact .inr (row5part5 n mem)
    · exact .inr (row5part6 n mem)
    · exact .inr (row5part7 n mem)
    · exact .inr (row5part8 n mem)
    · exact .inr (row5part9 n mem)
    · exact .inr (row5part10 n mem)
    · exact .inr (row5part11 n mem)
  · intro n hn
    change n ∈ ([-14, -13] ++ ([-12, -11] ++ ([-10] ++ ([-9, -8, -7, -6] ++ ([-5, -4, -3, -2, -1, 0] ++ ([1, 2, 3, 4, 5, 6] ++ ([7] ++ ([8, 9] ++ ([10, 11] ++ ([12, 13] ++ ([14, 15]))))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row6part0 n mem)
    · exact .inr (row6part1 n mem)
    · exact .inr (row6part2 n mem)
    · exact .inr (row6part3 n mem)
    · exact .inr (row6part4 n mem)
    · exact .inr (row6part5 n mem)
    · exact .inr (row6part6 n mem)
    · exact .inr (row6part7 n mem)
    · exact .inr (row6part8 n mem)
    · exact .inr (row6part9 n mem)
    · exact .inr (row6part10 n mem)
  · intro n hn
    change n ∈ ([-14, -13] ++ ([-12, -11] ++ ([-10, -9] ++ ([-8, -7, -6] ++ ([-5, -4] ++ ([-3, -2] ++ ([-1, 0, 1] ++ ([2, 3] ++ ([4, 5] ++ ([6, 7, 8] ++ ([9, 10] ++ ([11, 12] ++ ([13, 14, 15]))))))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row7part0 n mem)
    · exact .inr (row7part1 n mem)
    · exact .inr (row7part2 n mem)
    · exact .inr (row7part3 n mem)
    · exact .inr (row7part4 n mem)
    · exact .inr (row7part5 n mem)
    · exact .inr (row7part6 n mem)
    · exact .inr (row7part7 n mem)
    · exact .inr (row7part8 n mem)
    · exact .inr (row7part9 n mem)
    · exact .inr (row7part10 n mem)
    · exact .inr (row7part11 n mem)
    · exact .inr (row7part12 n mem)
  · intro n hn
    change n ∈ ([-14] ++ ([-13, -12] ++ ([-11, -10] ++ ([-9, -8] ++ ([-7] ++ ([-6] ++ ([-5, -4, -3, -2] ++ ([-1, 0, 1, 2] ++ ([3, 4, 5] ++ ([6, 7] ++ ([8, 9] ++ ([10, 11] ++ ([12, 13] ++ ([14, 15])))))))))))))) at hn
    simp only [List.mem_append] at hn
    rcases hn with mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem | mem
    · exact .inr (row8part0 n mem)
    · exact .inr (row8part1 n mem)
    · exact .inr (row8part2 n mem)
    · exact .inr (row8part3 n mem)
    · exact .inr (row8part4 n mem)
    · exact .inr (row8part5 n mem)
    · exact .inr (row8part6 n mem)
    · exact .inr (row8part7 n mem)
    · exact .inr (row8part8 n mem)
    · exact .inr (row8part9 n mem)
    · exact .inr (row8part10 n mem)
    · exact .inr (row8part11 n mem)
    · exact .inr (row8part12 n mem)
    · exact .inr (row8part13 n mem)

theorem closed : Refuted (Charts.plane[58]?.getD []) := by
  have eq : Charts.plane[58]?.getD [] = panel.pts.map lift := by decide +kernel
  rw [eq]
  exact sound (holes := holes) valid all_rows

end Second.P58
end

-- SecondTierH444
section
namespace Second

theorem complete444 :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 :=
  P60.smaller P58.closed

end Second
end

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := Second.complete444
