import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Credit: @corashallit
-- Prepared by OpenAI Codex, an AI agent.

/-!
# The planar chart 30 obstruction for Gasca–Maeztu at n = 7

Translate and scale the six points to -1, 0, 1, 2, t, 1-t with t = y/x.
The chart distinguishes all sixteen nonzero formal differences even
after evaluation at t. The six values F(z) = f(m+xz)/x are distinct
members of this list. They satisfy

    (r-z)(F(z)+l) = h,    r = (K-m)/x,   l = L/x,   h = KL/x².

Write a, b, c for F(-1), F(0), F(1). With X = b-a, Y = c-b and
k = X-Y we have k ≠ 0, lk = -bk-2XY and

    (F(z)-b)(X+Y+zk) = 2zXY.

At z = 2, t, 1-t this gives one quadratic and two cubics in t.
We only need necessary conditions on their common roots. Polynomial
elimination, including the cases of degree drop, uses integer coefficients.

To finish, write s for the sum of the six outputs. The two added
endpoints have normalized displacement l+s. Two hits at step l force
l or l-s to be an internal difference. Only the steps ±1 have three
internal hits, so unless b or c is such a step, both must use an added
endpoint. Comparing these hits gives the alternatives in PairOK.

The finite search uses reflection of the inputs and negation of the
outputs. The kernel checks emptiness in blocks. The remaining lemmas
show that every putative configuration would survive the search.
-/

namespace PlanarThirty

/- An affine form is u + v t. Quadratic coefficients are in decreasing
   order. A cubic is a leading coefficient and a quadratic tail. -/
structure Form where
  u : ℤ
  v : ℤ
  deriving DecidableEq

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ

structure Cubic where
  h : ℤ
  q : Quad

def Form.sub (x y : Form) : Form := ⟨x.u-y.u, x.v-y.v⟩
def Form.add (x y : Form) : Form := ⟨x.u+y.u, x.v+y.v⟩
def Form.times (x y : Form) : Quad :=
  ⟨x.v*y.v, x.u*y.v+x.v*y.u, x.u*y.u⟩
def Quad.sub (x y : Quad) : Quad := ⟨x.a-y.a, x.b-y.b, x.c-y.c⟩
def Quad.add (x y : Quad) : Quad := ⟨x.a+y.a, x.b+y.b, x.c+y.c⟩
def Quad.twice (x : Quad) : Quad := ⟨2*x.a, 2*x.b, 2*x.c⟩
def Quad.byT (x : Quad) : Cubic := ⟨x.a, ⟨x.b, x.c, 0⟩⟩
def Quad.lift (x : Quad) : Cubic := ⟨0, x⟩
def Cubic.add (x y : Cubic) : Cubic := ⟨x.h+y.h, x.q.add y.q⟩
def Cubic.sub (x y : Cubic) : Cubic := ⟨x.h-y.h, x.q.sub y.q⟩

def zeroF : Form := ⟨0,0⟩
def oneF : Form := ⟨1,0⟩
def negF : Form := ⟨-1,0⟩
def pts : List Form := [negF, zeroF, oneF, ⟨2,0⟩, ⟨0,1⟩, ⟨1,-1⟩]

def diffs : List Form :=
  [⟨-3,0⟩, ⟨-2,0⟩, ⟨-2,1⟩, ⟨-1,-1⟩, negF, ⟨-1,1⟩, ⟨-1,2⟩, ⟨0,-1⟩,
   ⟨0,1⟩, ⟨1,-2⟩, ⟨1,-1⟩, oneF, ⟨1,1⟩, ⟨2,-1⟩, ⟨2,0⟩, ⟨3,0⟩]

def pool : List Form := zeroF :: diffs

/- Each of these is a difference between distinct members of pool, so
   none vanishes in a realization with the prescribed difference table. -/
def forbidden : List Form :=
  [⟨0,1⟩, ⟨-1,1⟩, ⟨-1,2⟩, ⟨1,1⟩, ⟨-2,1⟩, ⟨-1,3⟩, ⟨-2,3⟩, ⟨1,2⟩,
   ⟨-3,2⟩, ⟨2,1⟩, ⟨-3,1⟩, ⟨3,1⟩, ⟨-4,1⟩, ⟨4,1⟩, ⟨-5,1⟩]

def Form.opp (x : Form) : Form := ⟨-x.u, -x.v⟩
def Form.size (x : Form) : ℕ :=
  x.u.natAbs*10 + x.v.natAbs*2 + (x.u*x.v).toNat

def starts : List Form :=
  [⟨-3,0⟩, ⟨-2,0⟩, ⟨-2,1⟩, ⟨-1,-1⟩, negF, ⟨-1,1⟩, ⟨-1,2⟩, ⟨0,-1⟩]

/- Eliminate t between a quadratic and a cubic. We need only a necessary
   test. If both vanish, their meet still vanishes, so returning 1 rules
   the case out. When the quadratic vanishes identically the filtering
   is deferred to the final incidence tests. -/
def unitQ : Quad := ⟨0,0,1⟩

def Quad.atRatio (p : Quad) (b c : ℤ) : ℤ :=
  (p.a*c-p.b*b)*c + p.c*b*b

def Cubic.atRatio (q : Cubic) (b c : ℤ) : ℤ :=
  q.q.atRatio b c * b - q.h*c*c*c

def Quad.meet (p : Quad) (q : Cubic) : Quad :=
  if p.a == 0 then
    if p.b == 0 || q.atRatio p.b p.c == 0 then p else unitQ
  else
    let k := p.a*q.q.a - q.h*p.b
    let b := p.a*(p.a*q.q.b - q.h*p.c) - k*p.b
    let c := p.a*p.a*q.q.c - k*p.c
    if b == 0 then
      if c == 0 then p else unitQ
    else if p.atRatio b c == 0 then ⟨0,b,c⟩ else unitQ

def Quad.isZero (p : Quad) : Bool := p.a == 0 && p.b == 0 && p.c == 0

def Quad.trim (p : Quad) : Quad :=
  if p.a == 0 then p else
    match forbidden.find? (fun f => p.atRatio f.v f.u == 0) with
    | none => p
    | some f => ⟨0, p.a*f.v, p.b*f.v - p.a*f.u⟩

def Quad.live (p : Quad) : Bool :=
  if p.a == 0 then
    if p.b == 0 then p.c == 0
    else !(forbidden.any fun f => f.u*p.b == f.v*p.c)
  else decide (0 ≤ p.b*p.b - 4*p.a*p.c)

def Quad.possible (p : Quad) (nonzero : Quad) : Bool :=
  p.live && (if p.a == 0 then
    if p.b == 0 then !nonzero.isZero else nonzero.atRatio p.b p.c != 0
  else nonzero.b*p.a != nonzero.a*p.b || nonzero.c*p.a != nonzero.a*p.c)

/- Put X = b-a, Y = c-b for the images at -1, 0 and 1.
   The slope denominator is X-Y and the numerator of L is N.
   The same cross-multiplied equation is tested at 2, t and 1-t. -/
def checkPair (b c s k : Form) (n w : Quad) : Bool :=
  b == oneF || b == negF || c == oneF || c == negF ||
    (w.meet ((n.sub ((b.sub s).times k)).lift)).live ||
    (w.meet ((n.sub ((c.sub s).times k)).lift)).live ||
    pool.any (fun h => (w.meet ((((b.sub c).sub h).times oneF).lift)).live ||
      (w.meet ((n.sub ((((b.add c).sub s).sub h).times k)).lift)).live)

def endFor (b c s k : Form) (n p : Quad) (q r : Cubic) (z : Quad) : Bool :=
  let w := if p.isZero then ((z.meet q).meet r).trim else p.meet z.lift
  w.possible n && checkPair b c s k n w

def checkEnd (b c s k : Form) (n p : Quad) (q r : Cubic) : Bool :=
  pool.any fun h =>
    endFor b c s k n p q r (n.sub (h.times k)) ||
    endFor b c s k n p q r (n.sub ((s.add h).times k))

def stage6 (b c s k u : Form) (n v p : Quad) (q : Cubic) (g : Form) : Bool :=
  let h := g.sub b
  let m := (h.times k).sub v
  let r := (((h.times u).add m).lift).sub m.byT
  let z := p.meet r
  z.live && checkEnd b c (s.add g) k n z q r

def stage5 (b c s k u : Form) (n v p : Quad) (left : List Form) (e : Form) : Bool :=
  let h := e.sub b
  let q := ((h.times u).lift).add (((h.times k).sub v).byT)
  let z := p.meet q
  z.live && ((left.erase e).any (stage6 b c (s.add e) k u n v z q))

def stage4 (a b c s k u : Form) (n v : Quad) (left : List Form) (d : Form) : Bool :=
  let p := ((d.sub b).times (u.add (k.add k))).sub v.twice
  decide (d.size ≤ a.size) && p.live && ((left.erase d).any (stage5 b c (s.add d) k u n v p (left.erase d)))

def stage3 (a b : Form) (left : List Form) (c : Form) : Bool :=
  let x := b.sub a
  let y := c.sub b
  let k := x.sub y
  let u := x.add y
  let v := (x.times y).twice
  let n := ((zeroF.sub b).times k).sub v
  k != zeroF && !n.isZero &&
    ((left.erase c).any (stage4 a b c ((a.add b).add c) k u n v (left.erase c)))

def stage2 (a b : Form) : Bool :=
  let left := (diffs.erase a).erase b
  a != b && left.any (stage3 a b left)

def stage1 (a : Form) : Bool :=
  diffs.any (stage2 a)

/- Split the finite check into small independent blocks to bound memory use. -/
private def group0 : List Form := [⟨-3,0⟩, ⟨-2,0⟩, ⟨-2,1⟩, ⟨-1,-1⟩]
private def group1 : List Form := [negF, ⟨-1,1⟩, ⟨-1,2⟩, ⟨0,-1⟩]
private def group2 : List Form := [⟨0,1⟩, ⟨1,-2⟩, ⟨1,-1⟩, oneF]
private def group3 : List Form := [⟨1,1⟩, ⟨2,-1⟩, ⟨2,0⟩, ⟨3,0⟩]

set_option maxHeartbeats 20000000 in
private lemma block_0_0 : group0.any (stage2 ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_0_1 : group1.any (stage2 ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_0_2 : group2.any (stage2 ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_0_3 : group3.any (stage2 ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_1_0 : group0.any (stage2 ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_1_1 : group1.any (stage2 ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_1_2 : group2.any (stage2 ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_1_3 : group3.any (stage2 ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_2_0 : group0.any (stage2 ⟨-2,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_2_1 : group1.any (stage2 ⟨-2,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_2_2 : group2.any (stage2 ⟨-2,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_2_3 : group3.any (stage2 ⟨-2,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_3_0 : group0.any (stage2 ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_3_1 : group1.any (stage2 ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_3_2 : group2.any (stage2 ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_3_3 : group3.any (stage2 ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_4_0 : group0.any (stage2 negF) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_4_1 : group1.any (stage2 negF) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_4_2 : group2.any (stage2 negF) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_4_3 : group3.any (stage2 negF) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_5_0 : group0.any (stage2 ⟨-1,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_5_1 : group1.any (stage2 ⟨-1,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_5_2 : group2.any (stage2 ⟨-1,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_5_3 : group3.any (stage2 ⟨-1,1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_6_0 : group0.any (stage2 ⟨-1,2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_6_1 : group1.any (stage2 ⟨-1,2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_6_2 : group2.any (stage2 ⟨-1,2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_6_3 : group3.any (stage2 ⟨-1,2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_7_0 : group0.any (stage2 ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_7_1 : group1.any (stage2 ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_7_2 : group2.any (stage2 ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block_7_3 : group3.any (stage2 ⟨0,-1⟩) = false := by decide +kernel

private lemma search_empty : starts.any stage1 = false := by
  have splitD : diffs = group0 ++ group1 ++ group2 ++ group3 := rfl
  simp only [starts, List.any_cons, List.any_nil, stage1, splitD, List.any_append,
    block_0_0, block_0_1, block_0_2, block_0_3,
    block_1_0, block_1_1, block_1_2, block_1_3,
    block_2_0, block_2_1, block_2_2, block_2_3,
    block_3_0, block_3_1, block_3_2, block_3_3,
    block_4_0, block_4_1, block_4_2, block_4_3,
    block_5_0, block_5_1, block_5_2, block_5_3,
    block_6_0, block_6_1, block_6_2, block_6_3,
    block_7_0, block_7_1, block_7_2, block_7_3,
    Bool.false_or]

/- The checking code above uses integers only. Interpret each form at a
   real number t to prove that no valid configuration can be discarded. -/
def Form.valAt (x : Form) (t : ℝ) := (x.u : ℝ) + (x.v : ℝ)*t
def Quad.valAt (x : Quad) (t : ℝ) := (x.a : ℝ)*t^2 + (x.b : ℝ)*t + (x.c : ℝ)
def Cubic.valAt (x : Cubic) (t : ℝ) := (x.h : ℝ)*t^3 + x.q.valAt t

private lemma sub_f (x y : Form) (t : ℝ) :
    (x.sub y).valAt t = x.valAt t - y.valAt t := by
  simp only [Form.sub, Form.valAt, Int.cast_sub]; ring

private lemma add_f (x y : Form) (t : ℝ) :
    (x.add y).valAt t = x.valAt t + y.valAt t := by
  simp only [Form.add, Form.valAt, Int.cast_add]; ring

private lemma opp_f (x : Form) (t : ℝ) : x.opp.valAt t = -x.valAt t := by
  simp only [Form.opp, Form.valAt, Int.cast_neg]; ring

private lemma zero_f (t : ℝ) : zeroF.valAt t = 0 := by simp [zeroF, Form.valAt]

private lemma one_f (t : ℝ) : oneF.valAt t = 1 := by simp [oneF, Form.valAt]

private lemma times_f (x y : Form) (t : ℝ) :
    (x.times y).valAt t = x.valAt t * y.valAt t := by
  simp only [Form.times, Form.valAt, Quad.valAt, Int.cast_add, Int.cast_mul]; ring

private lemma sub_q (x y : Quad) (t : ℝ) :
    (x.sub y).valAt t = x.valAt t - y.valAt t := by
  simp only [Quad.sub, Quad.valAt, Int.cast_sub]; ring

private lemma add_q (x y : Quad) (t : ℝ) :
    (x.add y).valAt t = x.valAt t + y.valAt t := by
  simp only [Quad.add, Quad.valAt, Int.cast_add]; ring

private lemma twice_q (x : Quad) (t : ℝ) : x.twice.valAt t = 2*x.valAt t := by
  simp only [Quad.twice, Quad.valAt, Int.cast_mul, Int.cast_ofNat]; ring

private lemma shift_q (x : Quad) (t : ℝ) : x.byT.valAt t = t*x.valAt t := by
  simp only [Quad.byT, Cubic.valAt, Quad.valAt, Int.cast_zero]; ring

private lemma lift_q (x : Quad) (t : ℝ) : x.lift.valAt t = x.valAt t := by
  simp [Quad.lift, Cubic.valAt]

private lemma add_c (x y : Cubic) (t : ℝ) :
    (x.add y).valAt t = x.valAt t + y.valAt t := by
  simp only [Cubic.add, Cubic.valAt, add_q, Int.cast_add]; ring

private lemma sub_c (x y : Cubic) (t : ℝ) :
    (x.sub y).valAt t = x.valAt t - y.valAt t := by
  simp only [Cubic.sub, Cubic.valAt, sub_q, Int.cast_sub]; ring

def Clean (t : ℝ) : Prop := ∀ f ∈ forbidden, f.valAt t ≠ 0

private lemma zero_test {p : Quad} (h : p.isZero = true) (t : ℝ) : p.valAt t = 0 := by
  simp only [Quad.isZero, Bool.and_eq_true, beq_iff_eq] at h
  simp [Quad.valAt, h.1.1, h.1.2, h.2]

private lemma at_ratio (p : Quad) (b c : ℤ) {t : ℝ} (h : (c : ℝ) = -b*t) :
    (p.atRatio b c : ℝ) = (b : ℝ)^2 * p.valAt t := by
  simp only [Quad.atRatio, Quad.valAt, Int.cast_sub, Int.cast_mul, Int.cast_add, h]
  ring

private lemma cubic_ratio (q : Cubic) (b c : ℤ) {t : ℝ} (h : (c : ℝ) = -b*t) :
    (q.atRatio b c : ℝ) = (b : ℝ)^3 * q.valAt t := by
  simp only [Cubic.atRatio, Cubic.valAt, Int.cast_sub, Int.cast_mul, at_ratio _ _ _ h, h]
  ring

private lemma meet_zero {p : Quad} {q : Cubic} {t : ℝ}
    (hp : p.valAt t = 0) (hq : q.valAt t = 0) : (p.meet q).valAt t = 0 := by
  unfold Quad.meet
  by_cases ha : p.a = 0
  · have hc : (p.c : ℝ) = -p.b*t := by
      simp only [Quad.valAt, ha, Int.cast_zero] at hp
      linarith
    have hq0 : q.atRatio p.b p.c = 0 := by
      exact_mod_cast (show (q.atRatio p.b p.c : ℝ) = 0 by rw [cubic_ratio _ _ _ hc, hq, mul_zero])
    simpa only [ha, hq0, beq_self_eq_true, Bool.or_true, ↓reduceIte] using hp
  rw [if_neg (by simpa using ha : ¬ (p.a == 0) = true)]
  let k := p.a*q.q.a - q.h*p.b
  let b := p.a*(p.a*q.q.b - q.h*p.c) - k*p.b
  let c := p.a*p.a*q.q.c - k*p.c
  have hc : (c : ℝ) = -b*t := by
    dsimp only [b, c, k]
    push_cast
    unfold Cubic.valAt at hq
    unfold Quad.valAt at hp hq
    linear_combination (p.a : ℝ)^2 * hq -
      ((p.a : ℝ)*q.h*t + (p.a : ℝ)*q.q.a - (q.h : ℝ)*p.b) * hp
  change (if b == 0 then if c == 0 then p else unitQ
    else if p.atRatio b c == 0 then ⟨0,b,c⟩ else unitQ).valAt t = 0
  by_cases hb : b = 0
  · have hc0 : c = 0 := by exact_mod_cast (show (c : ℝ) = 0 by simpa [hb] using hc)
    simpa only [hb, hc0, beq_self_eq_true, ↓reduceIte] using hp
  have hz : p.atRatio b c = 0 := by
    exact_mod_cast (show (p.atRatio b c : ℝ) = 0 by rw [at_ratio _ _ _ hc, hp, mul_zero])
  simp only [hb, hz, beq_iff_eq, ↓reduceIte, Quad.valAt, Int.cast_zero, hc]
  ring

private lemma trim_zero {p : Quad} {t : ℝ} (ht : Clean t) (hp : p.valAt t = 0) :
    p.trim.valAt t = 0 := by
  unfold Quad.trim
  split
  · exact hp
  split
  · exact hp
  next f hf =>
    have hne := ht f (List.mem_of_find?_eq_some hf)
    have hf0 := List.find?_some hf
    have root : p.atRatio f.v f.u = 0 := beq_iff_eq.mp hf0
    apply (mul_eq_zero.mp (show f.valAt t *
      (Quad.mk 0 (p.a*f.v) (p.b*f.v - p.a*f.u)).valAt t = 0 from ?_)).resolve_left hne
    have hroot : (p.atRatio f.v f.u : ℝ) = 0 := by exact_mod_cast root
    unfold Quad.atRatio at hroot
    unfold Form.valAt Quad.valAt at *
    push_cast at *
    linear_combination (f.v : ℝ)^2 * hp - hroot

private lemma live_of_zero {p : Quad} {t : ℝ} (ht : Clean t) (hp : p.valAt t = 0) :
    p.live = true := by
  unfold Quad.live
  by_cases ha : p.a = 0
  · simp only [ha, beq_self_eq_true, ↓reduceIte]
    simp only [Quad.valAt, ha, Int.cast_zero, zero_mul, zero_add] at hp
    by_cases hb : p.b = 0
    · have hc : p.c = 0 := by simpa [hb] using hp
      simp [hb, hc]
    simp only [beq_iff_eq, hb, ↓reduceIte, Bool.not_eq_true', List.any_eq_false]
    intro f hf he
    have hz : (f.u : ℝ)*p.b = (f.v : ℝ)*p.c := by exact_mod_cast he
    apply ht f hf
    apply (mul_eq_zero.mp (show f.valAt t * (p.b : ℝ) = 0 from ?_)).resolve_right
      (by exact_mod_cast hb)
    unfold Form.valAt
    linear_combination hz + (f.v : ℝ)*hp
  simp only [beq_iff_eq, ha, ↓reduceIte, decide_eq_true_eq]
  have hs : (0 : ℝ) ≤ (p.b : ℝ)*p.b - 4*(p.a : ℝ)*p.c := by
    unfold Quad.valAt at hp
    linear_combination sq_nonneg (2*(p.a : ℝ)*t+p.b) + 4*(p.a : ℝ)*hp
  exact_mod_cast hs

private lemma possible_of_zero {p n : Quad} {t : ℝ} (ht : Clean t) (hp : p.valAt t = 0)
    (hn : n.valAt t ≠ 0) : p.possible n = true := by
  simp only [Quad.possible, live_of_zero ht hp, Bool.true_and]
  by_cases ha : p.a = 0
  · have hc : (p.c : ℝ) = -p.b*t := by
      simp only [Quad.valAt, ha, Int.cast_zero] at hp
      linarith
    by_cases hb : p.b = 0
    · simp [ha, hb]
      cases h : n.isZero with
      | false => rfl
      | true => exact (hn (zero_test h t)).elim
    have h : n.atRatio p.b p.c ≠ 0 := by
      have nz : (n.atRatio p.b p.c : ℝ) ≠ 0 := by
        rw [at_ratio _ _ _ hc]
        exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hb)) hn
      exact_mod_cast nz
    simp [ha, hb, h]
  simp only [beq_iff_eq, ha, ↓reduceIte, Bool.or_eq_true, bne_iff_ne]
  by_contra! h
  have hb : (n.b : ℝ)*p.a = (n.a : ℝ)*p.b := by exact_mod_cast h.1
  have hc : (n.c : ℝ)*p.a = (n.a : ℝ)*p.c := by exact_mod_cast h.2
  have hh : n.valAt t * p.a = 0 := by
    unfold Quad.valAt at hp ⊢
    linear_combination (n.a : ℝ)*hp + t*hb + hc
  exact mul_ne_zero hn (by exact_mod_cast ha) hh

/- Two necessary incidence tests. Here h is the displacement from the
   exceptional source to the exceptional target. See edge_conditions
   below for the counting argument. -/
def Listed (t x : ℝ) : Prop := ∃ d ∈ pool, d.valAt t = x

def PairOK (t : ℝ) (b c : Form) (h : ℝ) : Prop :=
  b = oneF ∨ b = negF ∨ c = oneF ∨ c = negF ∨
  b.valAt t = h ∨ c.valAt t = h ∨
  Listed t (b.valAt t - c.valAt t) ∨ Listed t (b.valAt t + c.valAt t - h)

def Edges (t : ℝ) (b c : Form) (s l : ℝ) : Prop :=
  (Listed t l ∨ Listed t (l-s)) ∧ PairOK t b c (l+s)

private lemma pair_ok {b c s k : Form} {n w : Quad} {t l : ℝ}
    (ht : Clean t) (hw : w.valAt t = 0) (hn : n.valAt t = l*k.valAt t)
    (h : PairOK t b c (l+s.valAt t)) : checkPair b c s k n w = true := by
  simp only [checkPair, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, or_assoc]
  have cut (u : Form) (e : u.valAt t = l) : (w.meet (n.sub (u.times k)).lift).live = true :=
    live_of_zero ht (meet_zero hw (by rw [lift_q, sub_q, times_f, hn, e, sub_self]))
  rcases h with hb|hb|hc|hc|hb|hc|⟨v,hv,eq⟩|⟨v,hv,eq⟩
  · exact .inl hb
  · exact .inr (.inl hb)
  · exact .inr (.inr (.inl hc))
  · exact .inr (.inr (.inr (.inl hc)))
  · exact .inr (.inr (.inr (.inr (.inl (cut _ (by rw [sub_f]; linarith))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (cut _ (by rw [sub_f]; linarith)))))))
  · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨v,hv,.inl ?_⟩)))))
    exact live_of_zero ht (meet_zero hw
      (by rw [lift_q, times_f, sub_f, sub_f, eq, sub_self, zero_mul]))
  · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨v,hv,.inr (cut _ ?_)⟩)))))
    rw [sub_f, sub_f, add_f]
    linarith

private lemma end_ok {b c s k : Form} {n p : Quad} {q r : Cubic} {t l : ℝ}
    (ht : Clean t) (hp : p.valAt t = 0) (hq : q.valAt t = 0) (hr : r.valAt t = 0)
    (hn : n.valAt t = l*k.valAt t) (nz : n.valAt t ≠ 0)
    (h : Edges t b c (s.valAt t) l) : checkEnd b c s k n p q r = true := by
  have ok (z : Quad) (eq : z.valAt t = 0) : endFor b c s k n p q r z = true := by
    have hw : (if p.isZero then ((z.meet q).meet r).trim else p.meet z.lift).valAt t = 0 := by
      split
      · exact trim_zero ht (meet_zero (meet_zero eq hq) hr)
      · exact meet_zero hp (by rw [lift_q, eq])
    simp only [endFor, possible_of_zero ht hw nz, pair_ok ht hw hn h.2, Bool.true_and]
  simp only [checkEnd, List.any_eq_true, Bool.or_eq_true]
  rcases h.1 with ⟨v,hv,he⟩|⟨v,hv,he⟩
  · exact ⟨v,hv,.inl (ok _ (by rw [sub_q, times_f, he, hn, sub_self]))⟩
  · refine ⟨v,hv,.inr (ok _ ?_)⟩
    rw [sub_q, times_f, add_f, he, hn]; ring

/- The first four differences are the images of the arithmetic progression
   -1, 0, 1, 2. The last two are the images of t and 1-t. -/
structure Pattern (t : ℝ) (a b c d e g : Form) (r l h : ℝ) : Prop where
  mem : [a,b,c,d,e,g] ⊆ diffs
  nd : [a,b,c,d,e,g].Nodup
  nz : l ≠ 0
  pa : (r+1)*(a.valAt t+l) = h
  pb : r*(b.valAt t+l) = h
  pc : (r-1)*(c.valAt t+l) = h
  pd : (r-2)*(d.valAt t+l) = h
  pe : (r-t)*(e.valAt t+l) = h
  pg : (r-(1-t))*(g.valAt t+l) = h
  edge : Edges t b c (a.valAt t+b.valAt t+c.valAt t+d.valAt t+e.valAt t+g.valAt t) l

def Faithful (t : ℝ) : Prop :=
  ∀ x ∈ pool, ∀ y ∈ pool, x.valAt t = y.valAt t → x = y

private lemma consume {x : Form} {xs ys : List Form} (sub : x :: xs ⊆ ys)
    (nd : (x :: xs).Nodup) : x ∈ ys ∧ xs ⊆ ys.erase x ∧ xs.Nodup := by
  obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
  refine ⟨sub (by simp), ?_, ht⟩
  intro z hz
  have h : z ≠ x := fun he => hx (he ▸ hz)
  exact (List.mem_erase_of_ne h).mpr (sub (List.mem_cons_of_mem _ hz))

private lemma projective {a b c r l h : ℝ} (ha : (r+1)*(a+l) = h)
    (hb : r*(b+l) = h) (hc : (r-1)*(c+l) = h) (hne : a ≠ b) :
    let x := b-a
    let y := c-b
    let k := x-y
    let u := x+y
    let v := 2*(x*y)
    k ≠ 0 ∧ (0-b)*k - v = l*k ∧
      ∀ z w : ℝ, (r-z)*(w+l) = h → (w-b)*(u+z*k) = z*v := by
  intro x y k u v
  have h₁ : r*x = a+l := by dsimp only [x]; linear_combination hb - ha
  have h₂ : r*y = c+l := by dsimp only [y]; linear_combination hc - hb
  have hk : r*k = -u := by dsimp only [k,u,x,y] at *; linear_combination h₁ - h₂
  have hn : (0-b)*k - v = l*k := by
    dsimp only [k,v,x,y] at *
    linear_combination (b-a)*h₂ - (c-b)*h₁
  refine ⟨?_, hn, ?_⟩
  · intro he
    rw [he, mul_zero] at hk
    dsimp only [u,k,x,y] at he hk
    exact hne (by linarith only [he, hk])
  · intro z w hz
    linear_combination (w-b)*hk - k*(hz-hb) + z*hn

private lemma check_three {a b c d e g k u : Form} {v n : Quad} {t l : ℝ}
    {xs : List Form} (mem : [d,e,g] ⊆ xs) (nd : [d,e,g].Nodup) (ord : d.size ≤ a.size)
    (ht : Clean t) (hn : n.valAt t = l*k.valAt t) (nz : n.valAt t ≠ 0)
    (hd : (d.valAt t-b.valAt t)*(u.valAt t+2*k.valAt t) = 2*v.valAt t)
    (he : (e.valAt t-b.valAt t)*(u.valAt t+t*k.valAt t) = t*v.valAt t)
    (hg : (g.valAt t-b.valAt t)*(u.valAt t+(1-t)*k.valAt t) = (1-t)*v.valAt t)
    (edge : Edges t b c (a.valAt t+b.valAt t+c.valAt t+d.valAt t+e.valAt t+g.valAt t) l) :
    stage4 a b c ((a.add b).add c) k u n v xs d = true := by
  let p := ((d.sub b).times (u.add (k.add k))).sub v.twice
  let q := (((e.sub b).times u).lift).add ((((e.sub b).times k).sub v).byT)
  let m := ((g.sub b).times k).sub v
  let r := ((((g.sub b).times u).add m).lift).sub m.byT
  have hp : p.valAt t = 0 := by
    dsimp only [p]
    rw [sub_q, times_f, sub_f, add_f, add_f, twice_q]
    linear_combination hd
  have hq : q.valAt t = 0 := by
    dsimp only [q]
    simp only [add_c, lift_q, shift_q, sub_q, times_f, sub_f]
    linear_combination he
  have hr : r.valAt t = 0 := by
    dsimp only [r,m]
    simp only [sub_c, lift_q, shift_q, sub_q, add_q, times_f, sub_f]
    linear_combination hg
  have hm := meet_zero hp hq
  have hz := meet_zero hm hr
  obtain ⟨_, m₁, d₁⟩ := consume mem nd
  obtain ⟨me, m₂, _⟩ := consume m₁ d₁
  have mg : g ∈ (xs.erase d).erase e := m₂ (by simp)
  simp only [stage4, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨⟨ord, live_of_zero ht hp⟩, e, me, ?_⟩
  simp only [stage5, Bool.and_eq_true, List.any_eq_true]
  refine ⟨live_of_zero ht hm, g, mg, ?_⟩
  simp only [stage6, Bool.and_eq_true]
  refine ⟨live_of_zero ht hz, end_ok ht hz hq hr hn nz ?_⟩
  simpa only [add_f] using edge

private lemma pattern_detected {t r l h : ℝ} {a b c d e g : Form}
    (ht : Clean t) (faith : Faithful t) (pat : Pattern t a b c d e g r l h)
    (ord : d.size ≤ a.size) : stage1 a = true := by
  obtain ⟨ma, m₁, d₁⟩ := consume pat.mem pat.nd
  obtain ⟨mb, m₂, d₂⟩ := consume m₁ d₁
  obtain ⟨mc, m₃, d₃⟩ := consume m₂ d₂
  have ab : a ≠ b := fun eq => (List.nodup_cons.mp pat.nd).1 (by simp [eq])
  have ab' : a.valAt t ≠ b.valAt t := fun eq =>
    ab (faith a (List.mem_cons_of_mem _ ma) b
      (List.mem_cons_of_mem _ (List.mem_of_mem_erase mb)) eq)
  obtain ⟨hk, hn, tests⟩ := projective pat.pa pat.pb pat.pc ab'
  let x := b.sub a
  let y := c.sub b
  let k := x.sub y
  let u := x.add y
  let v := (x.times y).twice
  let n := ((zeroF.sub b).times k).sub v
  have k0 : k.valAt t ≠ 0 := by simpa only [k, x, y, sub_f] using hk
  have ne : k ≠ zeroF := fun he => k0 (he ▸ zero_f t)
  have en : n.valAt t = l*k.valAt t := by
    simpa only [n, v, k, x, y, sub_q, times_f, sub_f, zero_f, twice_q] using hn
  have nz : n.valAt t ≠ 0 := en.symm ▸ mul_ne_zero pat.nz k0
  have nz' : n.isZero = false := by
    cases he : n.isZero with
    | false => rfl
    | true => exact (nz (zero_test he t)).elim
  refine List.any_eq_true.mpr ⟨b, List.mem_of_mem_erase mb, ?_⟩
  simp only [stage2, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  refine ⟨ab, c, mc, ?_⟩
  simp only [stage3, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true]
  refine ⟨⟨ne, nz'⟩, d, m₃ (by simp), check_three (u := u) (v := v)
    m₃ d₃ ord ht en nz ?_ ?_ ?_ pat.edge⟩
  · simpa only [u, k, v, x, y, sub_f, add_f, twice_q, times_f] using tests _ _ pat.pd
  · simpa only [u, k, v, x, y, sub_f, add_f, twice_q, times_f] using tests _ _ pat.pe
  · simpa only [u, k, v, x, y, sub_f, add_f, twice_q, times_f] using tests _ _ pat.pg

/- The search uses two symmetries. Reflecting the six inputs reverses
   the progression and exchanges t and 1-t. Negating every output
   negates the two displacements. -/
private lemma opp_opp (x : Form) : x.opp.opp = x := by
  cases x; simp [Form.opp]

private lemma opp_size (x : Form) : x.opp.size = x.size := by
  simp [Form.opp, Form.size]

private lemma opp_eq (x y : Form) : x.opp = y ↔ x = y.opp := by
  exact ⟨fun h => by rw [← h, opp_opp], fun h => by rw [h, opp_opp]⟩

private lemma listed_neg {t z : ℝ} (h : Listed t z) : Listed t (-z) := by
  have chk : ∀ d ∈ pool, d.opp ∈ pool := by decide +kernel
  obtain ⟨d,hd,rfl⟩ := h
  exact ⟨d.opp, chk d hd, opp_f d t⟩

private lemma listed_neg_iff (t z : ℝ) : Listed t (-z) ↔ Listed t z :=
  ⟨fun h => by simpa only [neg_neg] using listed_neg h, listed_neg⟩

private lemma pair_reverse {t h : ℝ} {b c : Form} (hp : PairOK t b c h) : PairOK t c b h := by
  simp only [PairOK, show c.valAt t - b.valAt t = -(b.valAt t - c.valAt t) by ring,
    listed_neg_iff, add_comm (c.valAt t) (b.valAt t)] at hp ⊢
  tauto

private lemma pair_neg {t h : ℝ} {b c : Form} (hp : PairOK t b c h) :
    PairOK t b.opp c.opp (-h) := by
  simp only [PairOK, opp_eq, show oneF.opp = negF by decide, show negF.opp = oneF by decide,
    opp_f, neg_inj, show -b.valAt t - -c.valAt t = -(b.valAt t - c.valAt t) by ring,
    show -b.valAt t + -c.valAt t - -h = -(b.valAt t + c.valAt t - h) by ring,
    listed_neg_iff] at hp ⊢
  tauto

variable {t r l h : ℝ} {a b c d e g : Form}

private lemma pattern_reverse (pat : Pattern t a b c d e g r l h) :
    Pattern t d c b a g e (1-r) l (-h) := by
  refine ⟨?_, ?_, pat.nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have m := pat.mem
    simp only [List.cons_subset] at m ⊢
    tauto
  · have nd := pat.nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd ⊢
    grind
  · linear_combination -pat.pd
  · linear_combination -pat.pc
  · linear_combination -pat.pb
  · linear_combination -pat.pa
  · linear_combination -pat.pg
  · linear_combination -pat.pe
  · rw [show d.valAt t+c.valAt t+b.valAt t+a.valAt t+g.valAt t+e.valAt t =
        a.valAt t+b.valAt t+c.valAt t+d.valAt t+e.valAt t+g.valAt t by ring]
    exact ⟨pat.edge.1, pair_reverse pat.edge.2⟩

private lemma pattern_neg (pat : Pattern t a b c d e g r l h) :
    Pattern t a.opp b.opp c.opp d.opp e.opp g.opp r (-l) (-h) := by
  refine ⟨?_, ?_, neg_ne_zero.mpr pat.nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have chk : ∀ f ∈ diffs, f.opp ∈ diffs := by decide +kernel
    change [a,b,c,d,e,g].map Form.opp ⊆ diffs
    intro f hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
    exact chk y (pat.mem hy)
  · exact pat.nd.map (show Function.Injective Form.opp from Function.LeftInverse.injective opp_opp)
  · rw [opp_f]; linear_combination -pat.pa
  · rw [opp_f]; linear_combination -pat.pb
  · rw [opp_f]; linear_combination -pat.pc
  · rw [opp_f]; linear_combination -pat.pd
  · rw [opp_f]; linear_combination -pat.pe
  · rw [opp_f]; linear_combination -pat.pg
  · simp only [Edges, opp_f]
    let s := a.valAt t+b.valAt t+c.valAt t+d.valAt t+e.valAt t+g.valAt t
    rw [show -a.valAt t + -b.valAt t + -c.valAt t + -d.valAt t + -e.valAt t + -g.valAt t = -s
      by dsimp only [s]; ring, show -l - -s = -(l-s) by ring, show -l + -s = -(l+s) by ring]
    exact ⟨pat.edge.1.imp listed_neg listed_neg, pair_neg pat.edge.2⟩

private lemma search_finds (ht : Clean t) (faith : Faithful t)
    (pat : Pattern t a b c d e g r l h) : starts.any stage1 = true := by
  have ordered {a b c d e g : Form} {r l h : ℝ}
      (p : Pattern t a b c d e g r l h) (le : d.size ≤ a.size) : starts.any stage1 = true := by
    have chk : ∀ x ∈ diffs, x ∈ starts ∨ x.opp ∈ starts := by decide +kernel
    rcases chk a (p.mem (by simp)) with ma | ma
    · exact List.any_eq_true.mpr ⟨a,ma,pattern_detected ht faith p le⟩
    · exact List.any_eq_true.mpr ⟨a.opp,ma,pattern_detected ht faith (pattern_neg p)
        (by rwa [opp_size, opp_size])⟩
  rcases le_total d.size a.size with le|le
  · exact ordered pat le
  · exact ordered (pattern_reverse pat) le

/- Decode the chart. Dividing by x turns the point coordinates into pts.
   The hypothesis on equality of differences is precisely what is needed
   for injectivity of the evaluation on pool. -/
def embed (p : Form) : ℤ × ℤ × ℤ := (p.u, p.v, 0)

def loc (m x t : ℝ) (u : Form) : ℝ := m+x*u.valAt t

structure Frame (S : Finset ℝ) (m x t : ℝ) : Prop where
  nz : x ≠ 0
  mem : ∀ z, z ∈ S ↔ ∃ p ∈ pts, loc m x t p = z
  faith : Faithful t

private lemma decode {S : Finset ℝ} {m x y e : ℝ}
    (hm : ∀ z, z ∈ S ↔ ∃ u ∈ pts.map embed,
      m+((u.1 : ℝ)*x + (u.2.1 : ℝ)*y + (u.2.2 : ℝ)*e) = z)
    (hd : ∀ i ∈ pts.map embed, ∀ j ∈ pts.map embed,
      ∀ p ∈ pts.map embed, ∀ q ∈ pts.map embed,
      ((i.1 : ℝ)-j.1)*x + ((i.2.1 : ℝ)-j.2.1)*y + ((i.2.2 : ℝ)-j.2.2)*e =
      ((p.1 : ℝ)-q.1)*x + ((p.2.1 : ℝ)-q.2.1)*y + ((p.2.2 : ℝ)-q.2.2)*e →
      (i.1-j.1, i.2.1-j.2.1, i.2.2-j.2.2) = (p.1-q.1, p.2.1-q.2.1, p.2.2-q.2.2)) :
    Frame S m x (y/x) := by
  have raw (i : Form) (hi : i ∈ pts) (j : Form) (hj : j ∈ pts)
      (p : Form) (hp : p ∈ pts) (q : Form) (hq : q ∈ pts)
      (eq : ((i.u : ℝ)-j.u)*x + ((i.v : ℝ)-j.v)*y =
        ((p.u : ℝ)-q.u)*x + ((p.v : ℝ)-q.v)*y) : i.sub j = p.sub q := by
    have h := hd _ (List.mem_map_of_mem (f := embed) hi) _
      (List.mem_map_of_mem (f := embed) hj) _ (List.mem_map_of_mem (f := embed) hp) _
      (List.mem_map_of_mem (f := embed) hq)
    simp only [embed, Int.cast_zero, sub_self, zero_mul, add_zero, eq, forall_const,
      Prod.mk.injEq, and_true] at h
    exact congrArg₂ Form.mk h.1 h.2
  have hx : x ≠ 0 := by
    intro ex
    have eq := raw oneF (by decide) zeroF (by decide) zeroF (by decide) zeroF (by decide)
      (by simp [oneF, zeroF, ex])
    exact (show oneF.sub zeroF ≠ zeroF.sub zeroF by decide) eq
  refine ⟨hx, ?_, ?_⟩
  · intro z
    rw [hm]
    have he (u : Form) : m + (((embed u).1 : ℝ)*x + ((embed u).2.1 : ℝ)*y +
        ((embed u).2.2 : ℝ)*e) = loc m x (y/x) u := by
      simp only [embed, Int.cast_zero, zero_mul, add_zero, loc, Form.valAt]
      field_simp
    constructor
    · rintro ⟨u,hu,eq⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact ⟨p,hp,(he p).symm.trans eq⟩
    · rintro ⟨u,hu,eq⟩
      exact ⟨embed u,List.mem_map_of_mem hu,(he u).trans eq⟩
  · have cover : ∀ f ∈ pool, ∃ i ∈ pts, ∃ j ∈ pts, i.sub j = f := by decide +kernel
    intro f hf g hg eq
    obtain ⟨i,hi,j,hj,rfl⟩ := cover f hf
    obtain ⟨p,hp,q,hq,rfl⟩ := cover g hg
    apply raw i hi j hj p hp q hq
    simp only [Form.sub, Form.valAt, Int.cast_sub] at eq
    field_simp at eq
    linarith only [eq]

variable {S : Finset ℝ} {m x : ℝ}

private lemma Frame.point (fr : Frame S m x t) {p : Form} (hp : p ∈ pts) :
    loc m x t p ∈ S := (fr.mem _).mpr ⟨p,hp,rfl⟩

private lemma Frame.clean (fr : Frame S m x t) : Clean t := by
  have table : ∀ f ∈ forbidden, ∃ u ∈ pool, ∃ v ∈ pool, u ≠ v ∧ u.sub v = f := by
    decide +kernel
  intro f hf zero
  obtain ⟨u,hu,v,hv,ne,rfl⟩ := table f hf
  rw [sub_f] at zero
  exact ne (fr.faith u hu v hv (sub_eq_zero.mp zero))

private lemma Frame.diff (fr : Frame S m x t) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    Listed t ((v-u)/x) := by
  have table : ∀ p ∈ pts, ∀ q ∈ pts, p.sub q ∈ pool := by decide +kernel
  obtain ⟨i,hi,rfl⟩ := (fr.mem u).mp hu
  obtain ⟨j,hj,rfl⟩ := (fr.mem v).mp hv
  refine ⟨_, table j hj i hi, ?_⟩
  rw [sub_f, eq_div_iff fr.nz]
  unfold loc
  ring

open Finset

/- A displacement with two hits is either internal to S or has both
   exceptional endpoints as witnesses. -/
private lemma two_hits (A B L : ℝ)
    (hc : 2 ≤ ((insert A S).filter fun z => z+L ∈ insert B S).card) :
    (∃ z ∈ S, z+L ∈ S) ∨ (A+L ∈ S ∧ B-L ∈ S) := by
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp hc
  simp only [mem_filter, mem_insert] at hu hv
  by_cases ha : u = A
  · subst u
    have vs := hv.1.resolve_left ne.symm
    rcases hv.2 with eq|hs
    · have al := hu.2.resolve_left (by intro e; exact ne (add_right_cancel (e.trans eq.symm)))
      exact .inr ⟨al, (eq_sub_iff_add_eq.mpr eq) ▸ vs⟩
    · exact .inl ⟨v,vs,hs⟩
  have us := hu.1.resolve_left ha
  rcases hu.2 with eq|hs
  · have val := hv.2.resolve_left (by intro e; exact ne (add_right_cancel (eq.trans e.symm)))
    rcases hv.1 with rfl|vs
    · exact .inr ⟨val, (eq_sub_iff_add_eq.mpr eq) ▸ us⟩
    · exact .inl ⟨v,vs,val⟩
  · exact .inl ⟨u,us,hs⟩

/- Only the unit step and its negative occur on three or more ordered
   pairs in the six-point chart. For each other step we exhibit a
   two-element cover of all its possible internal sources. -/
private lemma small_count (fr : Frame S m x t) {d : Form} (hd : d ∈ diffs)
    (pos : d ≠ oneF) (neg : d ≠ negF) :
    (S.filter fun z => z+x*d.valAt t ∈ S).card ≤ 2 := by
  have table : ∀ k ∈ diffs, k ≠ oneF → k ≠ negF →
      ∃ p ∈ pts, ∃ q ∈ pts, ∀ i ∈ pts, ∀ j ∈ pts,
        j.sub i = k → i = p ∨ i = q := by decide +kernel
  have closed : ∀ i ∈ pts, ∀ j ∈ pts, j.sub i ∈ pool := by decide +kernel
  obtain ⟨p,_,q,_,cover⟩ := table d hd pos neg
  have sub : (S.filter fun z => z+x*d.valAt t ∈ S) ⊆ {loc m x t p, loc m x t q} := by
    intro z hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := (fr.mem z).mp hz
    obtain ⟨j,hj,h⟩ := (fr.mem _).mp hs
    have he : (j.sub i).valAt t = d.valAt t := by
      rw [sub_f]
      apply mul_left_cancel₀ fr.nz
      unfold loc at h
      linarith only [h]
    have e := fr.faith _ (closed i hi j hj) d (List.mem_cons_of_mem _ hd) he
    rcases cover i hi j hj e with rfl | rfl <;> simp
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))

private lemma third_hit (fr : Frame S m x t) {d : Form} (hd : d ∈ diffs)
    (pos : d ≠ oneF) (neg : d ≠ negF) (A B : ℝ)
    (hits : 3 ≤ ((insert A S).filter fun z => z+x*d.valAt t ∈ insert B S).card) :
    d.valAt t = (B-A)/x ∨ A+x*d.valAt t ∈ S ∨ B-x*d.valAt t ∈ S := by
  by_contra! h
  have sub : ((insert A S).filter fun z => z+x*d.valAt t ∈ insert B S) ⊆
      (S.filter fun z => z+x*d.valAt t ∈ S) := by
    intro z hz
    simp only [mem_filter, mem_insert] at hz ⊢
    rcases hz with ⟨rfl|hs,eq|hs'⟩
    · exact (h.1 ((eq_div_iff fr.nz).mpr (by linarith only [eq]))).elim
    · exact (h.2.1 hs').elim
    · exact (h.2.2 ((eq_sub_iff_add_eq.mpr eq) ▸ hs)).elim
    · exact ⟨hs,hs'⟩
  exact absurd (hits.trans ((card_le_card sub).trans (small_count fr hd pos neg))) (by decide)

private lemma Frame.delta (fr : Frame S m x t) {u v z : ℝ} (hu : u ∈ S) (hv : v ∈ S)
    (he : v-u = z*x) : Listed t z := by
  rw [← (div_eq_iff fr.nz).mpr he]
  exact fr.diff hu hv

/- If both the second and the third displacement need an exterior hit,
   subtract them when the exterior endpoints agree. When they differ,
   add the displacements and subtract the distance between the endpoints. -/
private lemma edge_conditions (fr : Frame S m x t) (A B L s : ℝ)
    (hs : (B-A)/x = L/x+s)
    (two : 2 ≤ ((insert A S).filter fun z => z+L ∈ insert B S).card)
    (mb : b ∈ diffs) (mc : c ∈ diffs)
    (hb : 3 ≤ ((insert A S).filter fun z => z+x*b.valAt t ∈ insert B S).card)
    (hc : 3 ≤ ((insert A S).filter fun z => z+x*c.valAt t ∈ insert B S).card) :
    Edges t b c s (L/x) := by
  have eq := (div_eq_iff fr.nz).mp hs
  have leq := div_mul_cancel₀ L fr.nz
  constructor
  · rcases two_hits A B L two with ⟨u,hu,hv⟩|⟨hu,hv⟩
    · exact .inl (fr.delta hu hv (by linarith only [leq]))
    · exact .inr (fr.delta hv hu (by linarith only [eq,leq]))
  · by_cases b1 : b = oneF
    · exact .inl b1
    by_cases b2 : b = negF
    · exact .inr (.inl b2)
    by_cases c1 : c = oneF
    · exact .inr (.inr (.inl c1))
    by_cases c2 : c = negF
    · exact .inr (.inr (.inr (.inl c2)))
    refine .inr (.inr (.inr (.inr ?_)))
    rcases third_hit fr mb b1 b2 A B hb with he|he
    · exact .inl (he.trans hs)
    rcases third_hit fr mc c1 c2 A B hc with hf|hf
    · exact .inr (.inl (hf.trans hs))
    refine .inr (.inr ?_)
    rcases he with he|he <;> rcases hf with hf|hf
    · exact .inl (fr.delta hf he (by ring))
    · exact .inr (fr.delta hf he (by linarith only [eq]))
    · exact .inr (fr.delta he hf (by linarith only [eq]))
    · exact .inl (fr.delta he hf (by ring))

/- Normalized coordinates satisfy (r-z)(F(z)+l) = h. Keeping the
   identity in product form avoids any division by a possible pole. -/
private lemma select_form (fr : Frame S m x t) {C : Finset ℝ}
    {K L : ℝ} {f : ℝ → ℝ} (no : 0 ∉ C) (internal : ∀ y ∈ C, ∃ u ∈ S, u+y ∈ S)
    (image : S.image f = C) (rule : ∀ z ∈ S, z*(f z+L) = K*f z)
    (i : Form) (hi : i ∈ pts) :
    ∃ d ∈ diffs, f (loc m x t i) = x*d.valAt t ∧
      ((K-m)/x - i.valAt t)*(d.valAt t+L/x) = K*L/x^2 := by
  have hz := fr.point hi
  have hc : f (loc m x t i) ∈ C := image ▸ mem_image_of_mem f hz
  obtain ⟨u,hu,hu'⟩ := internal _ hc
  obtain ⟨d,hd,he⟩ := fr.diff hu hu'
  rw [add_sub_cancel_left, eq_div_iff fr.nz, mul_comm] at he
  have h : d ∈ diffs := by
    rcases List.mem_cons.mp hd with rfl | hs
    · rw [zero_f, mul_zero] at he
      exact (no (he ▸ hc)).elim
    · exact hs
  refine ⟨d,h,he.symm,?_⟩
  have h0 := rule _ hz
  rw [← he] at h0
  unfold loc at h0
  have hx := fr.nz
  field_simp
  linear_combination -h0

private lemma image_data (fr : Frame S m x t) {C : Finset ℝ} {f : ℝ → ℝ}
    (image : S.image f = C) (card : C.card = 6)
    (ha : f (loc m x t negF) = x*a.valAt t)
    (hb : f (loc m x t zeroF) = x*b.valAt t)
    (hc : f (loc m x t oneF) = x*c.valAt t)
    (hd : f (loc m x t ⟨2,0⟩) = x*d.valAt t)
    (he : f (loc m x t ⟨0,1⟩) = x*e.valAt t)
    (hg : f (loc m x t ⟨1,-1⟩) = x*g.valAt t) :
    [a,b,c,d,e,g].Nodup ∧
    C.sum id = x*(a.valAt t + b.valAt t + c.valAt t + d.valAt t + e.valAt t + g.valAt t) := by
  let out := fun u : Form => x*u.valAt t
  let values := [a,b,c,d,e,g].map out
  have eq : values.toFinset = C := by
    ext z
    rw [← image, mem_image, List.mem_toFinset]
    have repr : (∃ y ∈ S, f y = z) ↔ ∃ i ∈ pts, f (loc m x t i) = z := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨u,hu,rfl⟩ := (fr.mem y).mp hy
        exact ⟨u,hu,rfl⟩
      · rintro ⟨u,hu,hu'⟩
        exact ⟨_,fr.point hu,hu'⟩
    have mapped : values = pts.map (fun i => f (loc m x t i)) := by
      simp only [values, out, pts, List.map_cons, List.map_nil, ha, hb, hc, hd, he, hg]
    rw [repr, mapped, List.mem_map]
  have nd : values.Nodup := by
    apply List.dedup_eq_self.mp
    apply (List.dedup_sublist values).eq_of_length
    rw [← List.card_toFinset, eq, card]
    rfl
  refine ⟨List.Nodup.of_map out nd,?_⟩
  rw [← eq, List.sum_toFinset _ nd]
  simp only [values, out, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, id_eq]
  ring

private lemma realized (fr : Frame S m x t) {C : Finset ℝ} {K L : ℝ} {f : ℝ → ℝ}
    (card : C.card = 6) (no : 0 ∉ C) (internal : ∀ y ∈ C, ∃ u ∈ S, u+y ∈ S)
    (nz : L ≠ 0) (image : S.image f = C) (rule : ∀ z ∈ S, z*(f z+L) = K*f z)
    (A B : ℝ) (shift : B-A = L+C.sum id)
    (two : 2 ≤ ((insert A S).filter fun z => z+L ∈ insert B S).card)
    (many : ∀ y ∈ C, 3 ≤ ((insert A S).filter fun z => z+y ∈ insert B S).card) :
    starts.any stage1 = true := by
  have pick := select_form fr no internal image rule
  obtain ⟨a,ma,ha,pa⟩ := pick negF (by decide)
  obtain ⟨b,mb,hb,pb⟩ := pick zeroF (by decide)
  obtain ⟨c,mc,hc,pc⟩ := pick oneF (by decide)
  obtain ⟨d,md,hd,pd⟩ := pick ⟨2,0⟩ (by decide)
  obtain ⟨e,me,he,pe⟩ := pick ⟨0,1⟩ (by decide)
  obtain ⟨g,mg,hg,pg⟩ := pick ⟨1,-1⟩ (by decide)
  obtain ⟨nd,total⟩ := image_data fr image card ha hb hc hd he hg
  have sb : x*b.valAt t ∈ C := by
    rw [← hb, ← image]
    exact mem_image_of_mem f (fr.point (by decide))
  have sc : x*c.valAt t ∈ C := by
    rw [← hc, ← image]
    exact mem_image_of_mem f (fr.point (by decide))
  have span : (B-A)/x = L/x +
      (a.valAt t + b.valAt t + c.valAt t + d.valAt t + e.valAt t + g.valAt t) := by
    rw [shift,total]
    have hx := fr.nz
    field_simp
  have inc := edge_conditions fr A B L _ span two mb mc (many _ sb) (many _ sc)
  have pat : Pattern t a b c d e g ((K-m)/x) (L/x) (K*L/x^2) := by
    refine ⟨?_,nd,div_ne_zero nz fr.nz,?_,?_,?_,?_,?_,?_,inc⟩
    · simp [List.cons_subset,ma,mb,mc,md,me,mg]
    · simpa only [show negF.valAt t = -1 by simp [negF, Form.valAt], sub_neg_eq_add] using pa
    · simpa only [zero_f,sub_zero] using pb
    · simpa only [one_f] using pc
    · simpa only [show (Form.mk 2 0).valAt t = 2 by simp [Form.valAt]] using pd
    · simpa only [show (Form.mk 0 1).valAt t = t by simp [Form.valAt]] using pe
    · simpa only [show (Form.mk 1 (-1)).valAt t = 1-t by simp [Form.valAt,sub_eq_add_neg]]
        using pg
  exact search_finds fr.clean fr.faith pat

end PlanarThirty

open PlanarThirty

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro S C _ card no internal L K nz _ f image _ rule A B _ _ shift
    augA augB two _ many chart
  obtain ⟨q,hq,x,y,e,m,hm,hd⟩ := chart
  let order : List Form := [zeroF, oneF, ⟨0,1⟩, ⟨2,0⟩, ⟨1,-1⟩, negF]
  change q ∈ [order.map embed] at hq
  rw [List.mem_singleton] at hq
  subst q
  have perm : (order.map embed).Perm (pts.map embed) := by
    dsimp only [order]
    decide +kernel
  simp only [perm.mem_iff] at hm hd
  have fr := decode hm hd
  have hs := realized fr card no internal nz image rule A B shift two (fun z hz => (many z hz).2.1)
  exact (by decide : true ≠ false) (hs.symm.trans search_empty)
