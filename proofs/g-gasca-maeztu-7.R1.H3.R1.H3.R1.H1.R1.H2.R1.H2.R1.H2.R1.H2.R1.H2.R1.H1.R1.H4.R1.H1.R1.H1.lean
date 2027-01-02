import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1

-- Credit: @corashallit
-- Prepared by OpenAI Codex, an AI agent.
-- Polynomial elimination and chart decoding adapted from our chart 30 proof.
-- Source: https://github.com/corashallit/open-math-agents/blob/698dea83425aef26f576d43cd8bdf862547d4ead/proofs/g-gasca-maeztu-7.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.lean

/-!
# Two planar charts for Gasca–Maeztu at n = 7

In chart 2 divide by the second scale and in chart 3 by the first.
After translating by m, both sets have the form

    S = m + x · {-j, 0, j, 3-j, t, -t},     j = 2 or 1 respectively.

The chart hypothesis makes the evaluation of formal differences
injective at t. Each of the six images F(z) = f(m+xz)/x is one of
these differences, and all six are distinct. Write r = (K-m)/x,
l = L/x and h = KL/x². Then (r-z)(F(z)+l) = h.

Let a,b,c be the images of -j,0,j. Put X = b-a, Y = c-b,
k = X-Y, u = j(X+Y), v = 2XY. The lemma projective gives

    k ≠ 0,    lk = -bk-v,    (F(z)-b)(u+zk) = zv.

The fourth image gives a quadratic p in t. Before choosing the
last two images, screen tests whether F(t)-b can be an integral
affine form. At a rational root we clear denominators. At an
irrational root we reduce modulo p, multiply by the conjugate and
compare the coefficients of 1 and t. We then impose both remaining
image equations by eliminating between quadratics and cubics.

For the final incidence tests let A and B be the two added points,
and let D = (B-A)/x. If a displacement y occurs only once inside
the six points, the required three hits must include A+xy and B-xy
in S. Hence 2y-D must also be a normalized difference. Comparing
these hits with a second displacement gives a sharper constraint.

The search uses the two symmetries t ↦ -t and F ↦ -F. Each block
is a kernel computation on integers. The rest of the proof shows
that any realization in either chart would have survived the search.
-/

namespace PlanarPairs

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

def Form.opp (x : Form) : Form := ⟨-x.u,-x.v⟩
def Form.flip (x : Form) : Form := ⟨x.u,-x.v⟩

/- The two charts differ only in the spacing of the central progression
   and the position of the fourth point. The flag is true for chart 2. -/
def step (m : Bool) : ℤ := if m then 2 else 1
def extra (m : Bool) : ℤ := if m then 1 else 2

def pts (m : Bool) : List Form :=
  [⟨-step m,0⟩, zeroF, ⟨step m,0⟩, ⟨extra m,0⟩, ⟨0,1⟩, ⟨0,-1⟩]

def shared : List Form :=
  [⟨-3,0⟩, ⟨-2,-1⟩, ⟨-2,0⟩, ⟨-2,1⟩, ⟨-1,-1⟩, negF, ⟨-1,1⟩, ⟨0,-2⟩, ⟨0,-1⟩,
   ⟨0,1⟩, ⟨0,2⟩, ⟨1,-1⟩, oneF, ⟨1,1⟩, ⟨2,-1⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,0⟩]

def diffs (m : Bool) : List Form :=
  if m then ⟨-4,0⟩ :: ⟨4,0⟩ :: shared else shared

def pool (m : Bool) : List Form := zeroF :: diffs m

def forbidden : List Form :=
  [⟨0,1⟩, ⟨1,1⟩, ⟨-1,1⟩, ⟨2,1⟩, ⟨-2,1⟩, ⟨1,2⟩, ⟨-1,2⟩, ⟨3,1⟩, ⟨-3,1⟩,
   ⟨1,3⟩, ⟨-1,3⟩, ⟨2,3⟩, ⟨-2,3⟩, ⟨3,2⟩, ⟨-3,2⟩, ⟨4,1⟩, ⟨-4,1⟩, ⟨5,1⟩, ⟨-5,1⟩]

def starts (m : Bool) : List Form :=
  (diffs m).filter fun a => decide (a.u ≤ 0 ∧ a.v ≤ 0)

def ordered (a b : Form) : Bool :=
  decide ((a.u = 0 → b.u ≤ 0) ∧ (a.v = 0 → b.v ≤ 0))

def singles (m : Bool) : List Form :=
  if m then
    [⟨-4,0⟩, ⟨-3,0⟩, ⟨-1,-1⟩, ⟨-1,1⟩, ⟨0,-2⟩,
     ⟨0,2⟩, ⟨1,-1⟩, ⟨1,1⟩, ⟨3,0⟩, ⟨4,0⟩]
  else
    [⟨-3,0⟩, ⟨-2,-1⟩, ⟨-2,1⟩, ⟨0,-2⟩, ⟨0,2⟩, ⟨2,-1⟩, ⟨2,1⟩, ⟨3,0⟩]

/- Eliminate t between a quadratic and a cubic. We need only a necessary
   test. If both vanish, their meet still vanishes, so returning 1 rules
   the case out. If the quadratic vanishes identically, keep the second
   polynomial when its degree is at most two. -/
def unitQ : Quad := ⟨0,0,1⟩

def Quad.atRatio (p : Quad) (b c : ℤ) : ℤ :=
  (p.a*c-p.b*b)*c + p.c*b*b

def Cubic.atRatio (q : Cubic) (b c : ℤ) : ℤ :=
  q.q.atRatio b c * b - q.h*c*c*c

def Quad.meet (p : Quad) (q : Cubic) : Quad :=
  if p.a == 0 then
    if p.b == 0 then (if q.h == 0 then q.q else p)
    else if q.atRatio p.b p.c == 0 then p else unitQ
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

/- If t = -c/b, multiplying an integral affine form in t by b gives
   an integer. Apply this to the image of t minus the image of 0. -/
def rationalCase (u k : Form) (v : Quad) (b c : ℤ) : Bool :=
  let lhs := (u.u*b-u.v*c)*b - (k.u*b-k.v*c)*c
  let rhs := -(v.atRatio b c)*c
  rhs.natAbs % lhs.natAbs == 0 &&
    !(forbidden.any fun f => f.u*b == f.v*c)

/- Work modulo p. The denominator u+t*k and numerator v reduce to
   linear expressions after multiplication by the leading coefficient
   of p. Multiplying by the conjugate clears the denominator. -/
def integralCase (u k : Form) (v p : Quad) : Bool :=
  let a := p.a*u.u - k.v*p.c
  let b := p.a*(u.v+k.u) - k.v*p.b
  let c := p.a*v.c - v.a*p.c
  let d := p.a*v.b - v.a*p.b
  let den := (p.a*a-p.b*b)*a+p.c*b*b
  let r := p.c*(b*c-a*d)
  let s := (p.a*c-p.b*d)*a+p.c*b*d
  r.natAbs % den.natAbs == 0 && s.natAbs % den.natAbs == 0

def screen (u k : Form) (v p : Quad) : Bool :=
  if p.a == 0 then
    if p.b == 0 then p.c == 0 else rationalCase u k v p.b p.c
  else
    let disc := p.b*p.b-4*p.a*p.c
    let w := (disc.toNat.sqrt : ℤ)
    decide (0 ≤ disc) &&
    (if w*w == disc then
      rationalCase u k v (2*p.a) (p.b+w) || rationalCase u k v (2*p.a) (p.b-w)
    else integralCase u k v p)

/- A root of w must pass the following tests. Write l for L in
   normalized units and s for the sum of the six normalized outputs.
   The displacement between the two extra endpoints is l+s. -/
def same (k : Form) (n w : Quad) (u : Form) : Bool :=
  (w.meet (n.sub (u.times k)).lift).live

def internal (m : Bool) (w : Quad) (u : Form) : Bool :=
  (pool m).any fun h => (w.meet ((u.sub h).times oneF).lift).live

def through (m : Bool) (s k : Form) (n w : Quad) (u : Form) : Bool :=
  (pool m).any fun h => same k n w ((u.sub s).sub h)

def checkSingle (m : Bool) (s k : Form) (n w : Quad) (u : Form) : Bool :=
  !(singles m).contains u || through m s k n w (u.add u)

def checkPair (m : Bool) (a b c s k : Form) (n w : Quad) : Bool :=
  if m then
    !(singles true).contains b || same k n w (a.sub s) ||
      (internal true w (a.sub b) && through true s k n w (a.add b))
  else
    b == oneF || b == negF || c == oneF || c == negF ||
    same k n w (b.sub s) || same k n w (c.sub s) ||
    internal false w (b.sub c) || through false s k n w (b.add c)

def endFor (m : Bool) (a b c e g s k : Form) (n p : Quad) (q r : Cubic) (z : Quad) : Bool :=
  let w := if p.isZero then ((z.meet q).meet r).trim else p.meet z.lift
  w.possible n && checkPair m a b c s k n w &&
    checkSingle m s k n w c && checkSingle m s k n w e && checkSingle m s k n w g

def checkEnd (m : Bool) (a b c e g s k : Form) (n p : Quad) (q r : Cubic) : Bool :=
  (pool m).any fun h =>
    endFor m a b c e g s k n p q r (n.sub (h.times k)) ||
    endFor m a b c e g s k n p q r (n.sub ((s.add h).times k))

def stage6 (m : Bool) (a b c e s k u : Form) (n v p : Quad) (q : Cubic) (g : Form) : Bool :=
  let h := g.sub b
  let r := ((h.times u).lift).sub (((h.times k).sub v).byT)
  let z := p.meet r
  z.live && checkEnd m a b c e g (s.add g) k n z q r

def stage5 (m : Bool) (a b c s k u : Form) (n v p : Quad) (left : List Form) (e : Form) : Bool :=
  let h := e.sub b
  let q := ((h.times u).lift).add (((h.times k).sub v).byT)
  let z := p.meet q
  z.live && (left.erase e).any (stage6 m a b c e (s.add e) k u n v z q)

def stage4 (m : Bool) (a b c s k u : Form) (n v : Quad) (left : List Form) (d : Form) : Bool :=
  let p := if m then ((d.sub b).times (u.add k)).sub v
    else ((d.sub b).times (u.add (k.add k))).sub v.twice
  screen u k v p && (left.erase d).any (stage5 m a b c (s.add d) k u n v p (left.erase d))

def stage3 (m : Bool) (a b : Form) (left : List Form) (c : Form) : Bool :=
  let x := b.sub a
  let y := c.sub b
  let k := x.sub y
  let u := if m then (x.add y).add (x.add y) else x.add y
  let v := (x.times y).twice
  let n := ((zeroF.sub b).times k).sub v
  k != zeroF && !n.isZero &&
    (left.erase c).any (stage4 m a b c ((a.add b).add c) k u n v (left.erase c))

def stage2 (m : Bool) (a b : Form) : Bool :=
  let left := ((diffs m).erase a).erase b
  ordered a b && a != b && left.any (stage3 m a b left)

def stage1 (m : Bool) (a : Form) : Bool :=
  (diffs m).any (stage2 m a)

def anyCase (m : Bool) : Bool := (starts m).any (stage1 m)

/- Split the calculation into blocks indexed by the first image and
   a group of possible second images. Each block is checked in the kernel. -/
private def group0 : List Form := [⟨-3,0⟩, ⟨-2,-1⟩, ⟨-2,0⟩, ⟨-2,1⟩]
private def group1 : List Form := [⟨-1,-1⟩, ⟨-1,0⟩, ⟨-1,1⟩, ⟨0,-2⟩]
private def group2 : List Form := [⟨0,-1⟩, ⟨0,1⟩, ⟨0,2⟩, ⟨1,-1⟩]
private def group3 : List Form := [⟨1,0⟩, ⟨1,1⟩, ⟨2,-1⟩, ⟨2,0⟩]
private def group4 : List Form := [⟨2,1⟩, ⟨3,0⟩]
private def group5 : List Form := [⟨-4,0⟩, ⟨4,0⟩]

set_option maxHeartbeats 20000000 in
private lemma block2_0_5 : group5.any (stage2 true ⟨-4,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_0_0 : group0.any (stage2 true ⟨-4,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_0_1 : group1.any (stage2 true ⟨-4,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_0_2 : group2.any (stage2 true ⟨-4,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_0_3 : group3.any (stage2 true ⟨-4,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_0_4 : group4.any (stage2 true ⟨-4,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_1_5 : group5.any (stage2 true ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_1_0 : group0.any (stage2 true ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_1_1 : group1.any (stage2 true ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_1_2 : group2.any (stage2 true ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_1_3 : group3.any (stage2 true ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_1_4 : group4.any (stage2 true ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_2_5 : group5.any (stage2 true ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_2_0 : group0.any (stage2 true ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_2_1 : group1.any (stage2 true ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_2_2 : group2.any (stage2 true ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_2_3 : group3.any (stage2 true ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_2_4 : group4.any (stage2 true ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_3_5 : group5.any (stage2 true ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_3_0 : group0.any (stage2 true ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_3_1 : group1.any (stage2 true ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_3_2 : group2.any (stage2 true ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_3_3 : group3.any (stage2 true ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_3_4 : group4.any (stage2 true ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_4_5 : group5.any (stage2 true ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_4_0 : group0.any (stage2 true ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_4_1 : group1.any (stage2 true ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_4_2 : group2.any (stage2 true ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_4_3 : group3.any (stage2 true ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_4_4 : group4.any (stage2 true ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_5_5 : group5.any (stage2 true ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_5_0 : group0.any (stage2 true ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_5_1 : group1.any (stage2 true ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_5_2 : group2.any (stage2 true ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_5_3 : group3.any (stage2 true ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_5_4 : group4.any (stage2 true ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_6_5 : group5.any (stage2 true ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_6_0 : group0.any (stage2 true ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_6_1 : group1.any (stage2 true ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_6_2 : group2.any (stage2 true ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_6_3 : group3.any (stage2 true ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_6_4 : group4.any (stage2 true ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_7_5 : group5.any (stage2 true ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_7_0 : group0.any (stage2 true ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_7_1 : group1.any (stage2 true ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_7_2 : group2.any (stage2 true ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_7_3 : group3.any (stage2 true ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block2_7_4 : group4.any (stage2 true ⟨0,-1⟩) = false := by decide +kernel

private lemma empty2 : anyCase true = false := by
  have hs : starts true = [⟨-4,0⟩, ⟨-3,0⟩, ⟨-2,-1⟩, ⟨-2,0⟩, ⟨-1,-1⟩, ⟨-1,0⟩, ⟨0,-2⟩, ⟨0,-1⟩] := by
    decide +kernel
  have hd : diffs true = group5 ++ group0 ++ group1 ++ group2 ++ group3 ++ group4 := rfl
  simp only [anyCase, hs, List.any_cons, List.any_nil, stage1, hd, List.any_append,
    block2_0_5, block2_0_0, block2_0_1, block2_0_2, block2_0_3, block2_0_4,
    block2_1_5, block2_1_0, block2_1_1, block2_1_2, block2_1_3, block2_1_4,
    block2_2_5, block2_2_0, block2_2_1, block2_2_2, block2_2_3, block2_2_4,
    block2_3_5, block2_3_0, block2_3_1, block2_3_2, block2_3_3, block2_3_4,
    block2_4_5, block2_4_0, block2_4_1, block2_4_2, block2_4_3, block2_4_4,
    block2_5_5, block2_5_0, block2_5_1, block2_5_2, block2_5_3, block2_5_4,
    block2_6_5, block2_6_0, block2_6_1, block2_6_2, block2_6_3, block2_6_4,
    block2_7_5, block2_7_0, block2_7_1, block2_7_2, block2_7_3, block2_7_4,
    Bool.false_or]

set_option maxHeartbeats 20000000 in
private lemma block3_0_0 : group0.any (stage2 false ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_0_1 : group1.any (stage2 false ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_0_2 : group2.any (stage2 false ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_0_3 : group3.any (stage2 false ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_0_4 : group4.any (stage2 false ⟨-3,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_1_0 : group0.any (stage2 false ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_1_1 : group1.any (stage2 false ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_1_2 : group2.any (stage2 false ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_1_3 : group3.any (stage2 false ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_1_4 : group4.any (stage2 false ⟨-2,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_2_0 : group0.any (stage2 false ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_2_1 : group1.any (stage2 false ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_2_2 : group2.any (stage2 false ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_2_3 : group3.any (stage2 false ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_2_4 : group4.any (stage2 false ⟨-2,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_3_0 : group0.any (stage2 false ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_3_1 : group1.any (stage2 false ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_3_2 : group2.any (stage2 false ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_3_3 : group3.any (stage2 false ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_3_4 : group4.any (stage2 false ⟨-1,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_4_0 : group0.any (stage2 false ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_4_1 : group1.any (stage2 false ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_4_2 : group2.any (stage2 false ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_4_3 : group3.any (stage2 false ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_4_4 : group4.any (stage2 false ⟨-1,0⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_5_0 : group0.any (stage2 false ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_5_1 : group1.any (stage2 false ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_5_2 : group2.any (stage2 false ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_5_3 : group3.any (stage2 false ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_5_4 : group4.any (stage2 false ⟨0,-2⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_6_0 : group0.any (stage2 false ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_6_1 : group1.any (stage2 false ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_6_2 : group2.any (stage2 false ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_6_3 : group3.any (stage2 false ⟨0,-1⟩) = false := by decide +kernel

set_option maxHeartbeats 20000000 in
private lemma block3_6_4 : group4.any (stage2 false ⟨0,-1⟩) = false := by decide +kernel

private lemma empty3 : anyCase false = false := by
  have hs : starts false = [⟨-3,0⟩, ⟨-2,-1⟩, ⟨-2,0⟩, ⟨-1,-1⟩, ⟨-1,0⟩, ⟨0,-2⟩, ⟨0,-1⟩] := by
    decide +kernel
  have hd : diffs false = group0 ++ group1 ++ group2 ++ group3 ++ group4 := rfl
  simp only [anyCase, hs, List.any_cons, List.any_nil, stage1, hd, List.any_append,
    block3_0_0, block3_0_1, block3_0_2, block3_0_3, block3_0_4,
    block3_1_0, block3_1_1, block3_1_2, block3_1_3, block3_1_4,
    block3_2_0, block3_2_1, block3_2_2, block3_2_3, block3_2_4,
    block3_3_0, block3_3_1, block3_3_2, block3_3_3, block3_3_4,
    block3_4_0, block3_4_1, block3_4_2, block3_4_3, block3_4_4,
    block3_5_0, block3_5_1, block3_5_2, block3_5_3, block3_5_4,
    block3_6_0, block3_6_1, block3_6_2, block3_6_3, block3_6_4,
    Bool.false_or]

private lemma search_empty (m : Bool) : anyCase m = false := by
  cases m
  · exact empty3
  · exact empty2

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
    by_cases hb : p.b = 0
    · by_cases hh : q.h = 0
      · simpa only [ha, hb, hh, beq_self_eq_true, ↓reduceIte, Cubic.valAt, Int.cast_zero,
          zero_mul, zero_add] using hq
      · simpa [ha,hb,hh] using hp
    · simpa [ha, hb, hq0] using hp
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

private lemma divides_check {a b : ℤ} (h : a ∣ b) :
    (b.natAbs % a.natAbs == 0) = true :=
  beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (Int.natAbs_dvd_natAbs.mpr h))

private lemma rational_ok {t : ℝ} {h u k : Form} {v : Quad} (ht : Clean t)
    (he : h.valAt t * (u.valAt t + t*k.valAt t) = t*v.valAt t)
    (b c : ℤ) (hb : b ≠ 0) (hc : (c : ℝ) = -b*t) :
    rationalCase u k v b c = true := by
  unfold rationalCase
  simp only [Bool.and_eq_true]
  constructor
  · apply divides_check
    refine ⟨h.u*b-h.v*c, ?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [at_ratio _ _ _ hc, hc]
    unfold Form.valAt at he
    linear_combination -(b : ℝ)^3 * he
  simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
  intro f hf hf0
  apply ht f hf
  have eq : (f.u : ℝ)*b = (f.v : ℝ)*c := by exact_mod_cast hf0
  rw [hc] at eq
  apply (mul_eq_zero.mp (show f.valAt t * (b : ℝ) = 0 from ?_)).resolve_right
    (by exact_mod_cast hb)
  unfold Form.valAt
  linear_combination eq

private lemma square_test {d : ℤ} (hd : IsSquare d) :
    (d.toNat.sqrt : ℤ)*d.toNat.sqrt = d := by
  obtain ⟨z,rfl⟩ := hd
  have h : (z*z).toNat = z.natAbs*z.natAbs := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (mul_self_nonneg z), Int.natCast_mul, Int.natCast_natAbs,
      ← abs_mul, abs_of_nonneg (mul_self_nonneg z)]
  rw [h, Nat.sqrt_eq, Int.natCast_natAbs, ← abs_mul, abs_of_nonneg (mul_self_nonneg z)]

/- For a nonsquare discriminant the two real numbers 1,t are
   linearly independent over the rationals. We only use integers. -/
def Independent (t : ℝ) : Prop :=
  ∀ x y : ℤ, (x : ℝ) + (y : ℝ)*t = 0 → x = 0 ∧ y = 0

private lemma independent_of_nonsquare {p : Quad} {t : ℝ} {d : ℤ}
    (hd : (2*(p.a : ℝ)*t+p.b)^2 = d)
    (ns : (d.toNat.sqrt : ℤ)*d.toNat.sqrt ≠ d) : Independent t := by
  intro x y h
  by_cases hy : y = 0
  · exact ⟨by simpa [hy] using h,hy⟩
  let z : ℚ := -(x : ℚ)/y
  have hz : (z : ℝ) = t := by
    unfold z
    push_cast
    apply (div_eq_iff (by exact_mod_cast hy : (y : ℝ) ≠ 0)).mpr
    linarith
  exfalso
  apply ns
  apply square_test
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨2*(p.a : ℚ)*z+p.b,?_⟩
  apply Rat.cast_injective (α := ℝ)
  push_cast
  rw [hz, ← hd, sq]

private lemma integral_ok {t : ℝ} {p v : Quad} {h u k : Form}
    (hi : Independent t) (hp : p.valAt t = 0)
    (he : h.valAt t * (u.valAt t + t*k.valAt t) = t*v.valAt t) :
    integralCase u k v p = true := by
  let a := p.a*u.u - k.v*p.c
  let b := p.a*(u.v+k.u) - k.v*p.b
  let c := p.a*v.c - v.a*p.c
  let d := p.a*v.b - v.a*p.b
  let den := (p.a*a-p.b*b)*a+p.c*b*b
  let r := p.c*(b*c-a*d)
  let s := (p.a*c-p.b*d)*a+p.c*b*d
  have he' : h.valAt t * ((a : ℝ) + b*t) = t*((c : ℝ) + d*t) := by
    dsimp only [a,b,c,d]
    push_cast
    unfold Quad.valAt at hp he
    simp only [Form.valAt] at he ⊢
    linear_combination (p.a : ℝ)*he + ((v.a : ℝ)*t-((h.u : ℝ)+h.v*t)*k.v)*hp
  let w : ℝ := p.a*(a : ℝ)-p.b*(b : ℝ)-p.a*(b : ℝ)*t
  have norm : ((a : ℝ)+b*t)*w = den := by
    dsimp only [den,w]
    push_cast
    unfold Quad.valAt at hp
    linear_combination -(b : ℝ)^2 * hp
  have reduce : t*((c : ℝ)+d*t)*w = (r : ℝ)+s*t := by
    dsimp only [r,s,w]
    push_cast
    unfold Quad.valAt at hp
    linear_combination ((a : ℝ)*d-(b : ℝ)*((c : ℝ)+d*t))*hp
  have main : h.valAt t * (den : ℝ) = (r : ℝ)+s*t := by
    rw [← norm, ← mul_assoc, he', reduce]
  obtain ⟨hx,hy⟩ := hi (h.u*den-r) (h.v*den-s) (by
    push_cast
    unfold Form.valAt at main
    linear_combination main)
  change (r.natAbs % den.natAbs == 0 && s.natAbs % den.natAbs == 0) = true
  rw [Bool.and_eq_true]
  exact ⟨divides_check ⟨h.u, (sub_eq_zero.mp hx).symm.trans (mul_comm _ _)⟩,
    divides_check ⟨h.v, (sub_eq_zero.mp hy).symm.trans (mul_comm _ _)⟩⟩

private lemma screen_ok {t : ℝ} {p v : Quad} {h u k : Form}
    (ht : Clean t) (hp : p.valAt t = 0)
    (he : h.valAt t * (u.valAt t + t*k.valAt t) = t*v.valAt t) :
    screen u k v p = true := by
  unfold screen
  by_cases ha : p.a = 0
  · simp only [ha, beq_self_eq_true, ↓reduceIte]
    simp only [Quad.valAt, ha, Int.cast_zero, zero_mul, zero_add] at hp
    by_cases hb : p.b = 0
    · have hc : p.c = 0 := by simpa [hb] using hp
      simp [hb,hc]
    · simp only [beq_iff_eq, hb, ↓reduceIte]
      exact rational_ok ht he _ _ hb (by linarith)
  rw [if_neg (by simpa using ha : ¬ (p.a == 0) = true)]
  let disc := p.b*p.b-4*p.a*p.c
  let w := (disc.toNat.sqrt : ℤ)
  have hd : (2*(p.a : ℝ)*t+p.b)^2 = disc := by
    dsimp only [disc]
    push_cast
    unfold Quad.valAt at hp
    linear_combination 4*(p.a : ℝ)*hp
  have hpos : 0 ≤ disc := by
    have h : 0 ≤ (disc : ℝ) := hd ▸ sq_nonneg (2*(p.a : ℝ)*t+p.b)
    exact_mod_cast h
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hpos, ?_⟩
  by_cases hw : w*w = disc
  · rw [if_pos (beq_iff_eq.mpr hw), Bool.or_eq_true]
    have e : (2*(p.a : ℝ)*t+p.b)^2 = (w : ℝ)^2 := by
      rw [hd, sq]
      exact_mod_cast hw.symm
    have hn : 2*p.a ≠ 0 := mul_ne_zero (by decide) ha
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq | eq
    · exact .inr (rational_ok ht he _ _ hn (by
        change ((p.b-w : ℤ) : ℝ) = _
        push_cast
        linarith))
    · exact .inl (rational_ok ht he _ _ hn (by
        change ((p.b+w : ℤ) : ℝ) = _
        push_cast
        linarith))
  rw [if_neg (by simpa using hw : ¬ (w*w == disc) = true)]
  exact integral_ok (independent_of_nonsquare hd hw) hp he

/- Incidences that the two augmented sets must realize. The special
   role of a step occurring just once inside the six points is that
   it has to use both added endpoints. -/
def Listed (M : Bool) (t x : ℝ) : Prop := ∃ d ∈ pool M, d.valAt t = x

def SingleOK (M : Bool) (t : ℝ) (u : Form) (h : ℝ) : Prop :=
  u ∈ singles M → Listed M t (u.valAt t + u.valAt t - h)

def Sharp (t : ℝ) (a b : Form) (h : ℝ) : Prop :=
  b ∈ singles true → a.valAt t = h ∨
    (Listed true t (a.valAt t - b.valAt t) ∧ Listed true t (a.valAt t + b.valAt t - h))

def PairOK (t : ℝ) (b c : Form) (h : ℝ) : Prop :=
  b = oneF ∨ b = negF ∨ c = oneF ∨ c = negF ∨ b.valAt t = h ∨ c.valAt t = h ∨
    Listed false t (b.valAt t - c.valAt t) ∨ Listed false t (b.valAt t + c.valAt t - h)

structure Edges (M : Bool) (t : ℝ) (a b c e g : Form) (s l : ℝ) : Prop where
  two : Listed M t l ∨ Listed M t (l-s)
  pair : if M then Sharp t a b (l+s) else PairOK t b c (l+s)
  singleC : SingleOK M t c (l+s)
  singleE : SingleOK M t e (l+s)
  singleG : SingleOK M t g (l+s)

variable {M : Bool} {t r l h : ℝ} {a b c d e g : Form}

private lemma same_ok {k u : Form} {n w : Quad}
    (ht : Clean t) (hw : w.valAt t = 0) (hn : n.valAt t = l*k.valAt t)
    (hu : u.valAt t = l) : same k n w u = true := by
  exact live_of_zero ht (meet_zero hw (by rw [lift_q, sub_q, times_f, hn, hu, sub_self]))

private lemma internal_ok {u : Form} {w : Quad}
    (ht : Clean t) (hw : w.valAt t = 0) (hu : Listed M t (u.valAt t)) :
    internal M w u = true := by
  obtain ⟨v,hv,he⟩ := hu
  refine List.any_eq_true.mpr ⟨v,hv, live_of_zero ht (meet_zero hw ?_)⟩
  rw [lift_q, times_f, sub_f, he, sub_self, zero_mul]

private lemma through_ok {s k u : Form} {n w : Quad}
    (ht : Clean t) (hw : w.valAt t = 0) (hn : n.valAt t = l*k.valAt t)
    (hu : Listed M t (u.valAt t - (l+s.valAt t))) : through M s k n w u = true := by
  obtain ⟨v,hv,he⟩ := hu
  refine List.any_eq_true.mpr ⟨v,hv,same_ok ht hw hn ?_⟩
  rw [sub_f,sub_f,he]
  ring

private lemma single_ok {s k u : Form} {n w : Quad}
    (ht : Clean t) (hw : w.valAt t = 0) (hn : n.valAt t = l*k.valAt t)
    (hu : SingleOK M t u (l+s.valAt t)) : checkSingle M s k n w u = true := by
  by_cases hm : u ∈ singles M
  · simp only [checkSingle, Bool.or_eq_true]
    exact .inr (through_ok ht hw hn (by rw [add_f]; exact hu hm))
  · simp [checkSingle, hm]

private lemma pair_ok {s k : Form} {n w : Quad}
    (ht : Clean t) (hw : w.valAt t = 0) (hn : n.valAt t = l*k.valAt t)
    (hp : if M then Sharp t a b (l+s.valAt t) else PairOK t b c (l+s.valAt t)) :
    checkPair M a b c s k n w = true := by
  cases M
  · change PairOK t b c (l+s.valAt t) at hp
    simp only [checkPair, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq, or_assoc]
    rcases hp with hb|hb|hc|hc|hb|hc|hi|ho
    · exact .inl hb
    · exact .inr (.inl hb)
    · exact .inr (.inr (.inl hc))
    · exact .inr (.inr (.inr (.inl hc)))
    · right; right; right; right; left
      exact same_ok ht hw hn (by rw [sub_f,hb]; ring)
    · right; right; right; right; right; left
      exact same_ok ht hw hn (by rw [sub_f,hc]; ring)
    · right; right; right; right; right; right; left
      exact internal_ok ht hw (by rw [sub_f]; exact hi)
    · right; right; right; right; right; right; right
      exact through_ok ht hw hn (by rw [add_f]; exact ho)
  · change Sharp t a b (l+s.valAt t) at hp
    simp only [checkPair, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, or_assoc]
    by_cases hb : b ∈ singles true
    · right
      rcases hp hb with ha | ⟨hi,ho⟩
      · exact .inl (same_ok ht hw hn (by rw [sub_f,ha]; ring))
      · exact .inr ⟨internal_ok ht hw (by rw [sub_f]; exact hi),
          through_ok ht hw hn (by rw [add_f]; exact ho)⟩
    · left
      simp [hb]

private lemma end_ok {s k : Form} {n p : Quad} {q r : Cubic}
    (ht : Clean t) (hp : p.valAt t = 0) (hq : q.valAt t = 0) (hr : r.valAt t = 0)
    (hn : n.valAt t = l*k.valAt t) (nz : n.valAt t ≠ 0)
    (z : Edges M t a b c e g (s.valAt t) l) : checkEnd M a b c e g s k n p q r = true := by
  have ok (x : Quad) (eq : x.valAt t = 0) : endFor M a b c e g s k n p q r x = true := by
    have hw : (if p.isZero then ((x.meet q).meet r).trim else p.meet x.lift).valAt t = 0 := by
      split
      · exact trim_zero ht (meet_zero (meet_zero eq hq) hr)
      · exact meet_zero hp (by rw [lift_q, eq])
    simp only [endFor, Bool.and_eq_true]
    exact ⟨⟨⟨⟨possible_of_zero ht hw nz, pair_ok ht hw hn z.pair⟩,
      single_ok ht hw hn z.singleC⟩, single_ok ht hw hn z.singleE⟩, single_ok ht hw hn z.singleG⟩
  simp only [checkEnd, List.any_eq_true, Bool.or_eq_true]
  rcases z.two with ⟨u,hu,he⟩|⟨u,hu,he⟩
  · exact ⟨u,hu,.inl (ok _ (by rw [sub_q, times_f, he, hn, sub_self]))⟩
  · refine ⟨u,hu,.inr (ok _ ?_)⟩
    rw [sub_q, times_f, add_f, he, hn]
    ring

/- The inputs are -j, 0, j, 3-j, t, -t where j = step M. -/
structure Pattern (M : Bool) (t : ℝ) (a b c d e g : Form) (r l h : ℝ) : Prop where
  mem : [a,b,c,d,e,g] ⊆ diffs M
  nd : [a,b,c,d,e,g].Nodup
  nz : l ≠ 0
  pa : (r+step M)*(a.valAt t+l) = h
  pb : r*(b.valAt t+l) = h
  pc : (r-step M)*(c.valAt t+l) = h
  pd : (r-extra M)*(d.valAt t+l) = h
  pe : (r-t)*(e.valAt t+l) = h
  pg : (r- -t)*(g.valAt t+l) = h
  edge : Edges M t a b c e g (a.valAt t+b.valAt t+c.valAt t+d.valAt t+e.valAt t+g.valAt t) l

def Faithful (M : Bool) (t : ℝ) : Prop :=
  ∀ x ∈ pool M, ∀ y ∈ pool M, x.valAt t = y.valAt t → x = y

private lemma consume {x : Form} {xs ys : List Form} (sub : x :: xs ⊆ ys)
    (nd : (x :: xs).Nodup) : x ∈ ys ∧ xs ⊆ ys.erase x ∧ xs.Nodup := by
  obtain ⟨hx, ht⟩ := List.nodup_cons.mp nd
  refine ⟨sub (by simp), ?_, ht⟩
  intro z hz
  have h : z ≠ x := fun he => hx (he ▸ hz)
  exact (List.mem_erase_of_ne h).mpr (sub (List.mem_cons_of_mem _ hz))

private lemma projective {a b c j : ℝ} (hj : j ≠ 0) (ha : (r+j)*(a+l) = h)
    (hb : r*(b+l) = h) (hc : (r-j)*(c+l) = h) (hne : a ≠ b) :
    let x := b-a
    let y := c-b
    let k := x-y
    let u := j*(x+y)
    let v := 2*(x*y)
    k ≠ 0 ∧ (0-b)*k - v = l*k ∧
      ∀ z w : ℝ, (r-z)*(w+l) = h → (w-b)*(u+z*k) = z*v := by
  intro x y k u v
  have h₁ : r*x = j*(a+l) := by dsimp only [x]; linear_combination hb - ha
  have h₂ : r*y = j*(c+l) := by dsimp only [y]; linear_combination hc - hb
  have hk : r*k = -u := by dsimp only [k,u,x,y] at *; linear_combination h₁ - h₂
  have hn : (0-b)*k - v = l*k := by
    apply mul_left_cancel₀ hj
    dsimp only [k,v,x,y] at *
    linear_combination (b-a)*h₂ - (c-b)*h₁
  refine ⟨?_, hn, ?_⟩
  · intro he
    rw [he, mul_zero] at hk
    have hxy := (mul_eq_zero.mp (show j*(x+y) = 0 by unfold u at hk; linarith)).resolve_left hj
    dsimp only [k,x,y] at he hxy
    exact hne (by linarith only [he, hxy])
  · intro z w hz
    linear_combination (w-b)*hk - k*(hz-hb) + z*hn

private lemma check_three {k u : Form} {v n : Quad} {xs : List Form}
    (mem : [d,e,g] ⊆ xs) (nd : [d,e,g].Nodup)
    (ht : Clean t) (hn : n.valAt t = l*k.valAt t) (nz : n.valAt t ≠ 0)
    (hd : (d.valAt t-b.valAt t)*(u.valAt t+extra M*k.valAt t) = extra M*v.valAt t)
    (he : (e.valAt t-b.valAt t)*(u.valAt t+t*k.valAt t) = t*v.valAt t)
    (hg : (g.valAt t-b.valAt t)*(u.valAt t+ -t*k.valAt t) = -t*v.valAt t)
    (edge : Edges M t a b c e g (a.valAt t+b.valAt t+c.valAt t+d.valAt t+e.valAt t+g.valAt t) l) :
    stage4 M a b c ((a.add b).add c) k u n v xs d = true := by
  let p := if M then ((d.sub b).times (u.add k)).sub v
    else ((d.sub b).times (u.add (k.add k))).sub v.twice
  let q := (((e.sub b).times u).lift).add ((((e.sub b).times k).sub v).byT)
  let r := (((g.sub b).times u).lift).sub ((((g.sub b).times k).sub v).byT)
  have hp : p.valAt t = 0 := by
    cases M <;>
      simp only [p, extra, Bool.false_eq_true, ↓reduceIte, Int.cast_ofNat, Int.cast_one,
        sub_q, times_f, sub_f, add_f, twice_q] at hd ⊢ <;> linear_combination hd
  have hq : q.valAt t = 0 := by
    simp only [q, add_c, lift_q, shift_q, sub_q, times_f, sub_f]
    linear_combination he
  have hr : r.valAt t = 0 := by
    simp only [r, sub_c, lift_q, shift_q, sub_q, times_f, sub_f]
    linear_combination hg
  have hs := screen_ok (h := e.sub b) (u := u) (k := k) (v := v) ht hp (by rw [sub_f]; exact he)
  have hm := meet_zero hp hq
  have hz := meet_zero hm hr
  obtain ⟨_, m₁, d₁⟩ := consume mem nd
  obtain ⟨me, m₂, _⟩ := consume m₁ d₁
  have mg : g ∈ (xs.erase d).erase e := m₂ (by simp)
  simp only [stage4, Bool.and_eq_true, List.any_eq_true]
  refine ⟨hs, e, me, ?_⟩
  simp only [stage5, Bool.and_eq_true, List.any_eq_true]
  refine ⟨live_of_zero ht hm, g, mg, ?_⟩
  simp only [stage6, Bool.and_eq_true]
  refine ⟨live_of_zero ht hz, end_ok ht hz hq hr hn nz ?_⟩
  simpa only [add_f] using edge

private lemma pattern_detected (ht : Clean t) (faith : Faithful M t)
    (pat : Pattern M t a b c d e g r l h) (ord : ordered a b = true) :
    stage1 M a = true := by
  obtain ⟨ma, m₁, d₁⟩ := consume pat.mem pat.nd
  obtain ⟨mb, m₂, d₂⟩ := consume m₁ d₁
  obtain ⟨mc, m₃, d₃⟩ := consume m₂ d₂
  have ab : a ≠ b := fun eq => (List.nodup_cons.mp pat.nd).1 (by simp [eq])
  have ab' : a.valAt t ≠ b.valAt t := fun eq =>
    ab (faith a (List.mem_cons_of_mem _ ma) b
      (List.mem_cons_of_mem _ (List.mem_of_mem_erase mb)) eq)
  have hj : (step M : ℝ) ≠ 0 := by cases M <;> norm_num [step]
  obtain ⟨hk, hn, tests⟩ := projective hj pat.pa pat.pb pat.pc ab'
  let x := b.sub a
  let y := c.sub b
  let k := x.sub y
  let u := if M then (x.add y).add (x.add y) else x.add y
  let v := (x.times y).twice
  let n := ((zeroF.sub b).times k).sub v
  have hu : u.valAt t = (step M : ℝ)*(x.valAt t + y.valAt t) := by
    cases M <;> simp [step, u, add_f]
    ring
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
  refine ⟨⟨ord,ab⟩, c, mc, ?_⟩
  simp only [stage3, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, List.any_eq_true]
  refine ⟨⟨ne, nz'⟩, d, m₃ (by simp), check_three (u := u) (v := v)
    m₃ d₃ ht en nz ?_ ?_ ?_ pat.edge⟩
  · simpa only [hu, k, v, x, y, sub_f, twice_q, times_f] using tests _ _ pat.pd
  · simpa only [hu, k, v, x, y, sub_f, twice_q, times_f] using tests _ _ pat.pe
  · simpa only [hu, k, v, x, y, sub_f, twice_q, times_f] using tests _ _ pat.pg

/- Negating all outputs lets us fix the sign of the first nonzero
   constant coefficient. This also reverses the added displacement. -/
private lemma opp_opp (x : Form) : x.opp.opp = x := by cases x; simp [Form.opp]

private lemma opp_eq (x y : Form) : x.opp = y ↔ x = y.opp :=
  ⟨fun h => by rw [← h, opp_opp], fun h => by rw [h, opp_opp]⟩

private lemma listed_neg {z : ℝ} (hz : Listed M t z) : Listed M t (-z) := by
  have chk : ∀ d ∈ pool M, d.opp ∈ pool M := by cases M <;> decide +kernel
  obtain ⟨d,hd,rfl⟩ := hz
  exact ⟨d.opp, chk d hd, opp_f d t⟩

private lemma listed_neg_iff (M : Bool) (t z : ℝ) : Listed M t (-z) ↔ Listed M t z :=
  ⟨fun h => by simpa only [neg_neg] using listed_neg h, listed_neg⟩

private lemma single_opp {x : Form} (hx : x.opp ∈ singles M) : x ∈ singles M := by
  have table : ∀ d ∈ singles M, d.opp ∈ singles M := by cases M <;> decide +kernel
  simpa only [opp_opp] using table _ hx

private lemma one_neg (hx : SingleOK M t a h) : SingleOK M t a.opp (-h) := by
  intro ha
  rw [opp_f, show -a.valAt t + -a.valAt t - -h = -(a.valAt t + a.valAt t - h) by ring]
  exact listed_neg (hx (single_opp ha))

private lemma sharp_neg (hs : Sharp t a b h) : Sharp t a.opp b.opp (-h) := by
  intro hb
  simp only [opp_f, neg_inj, show -a.valAt t - -b.valAt t = -(a.valAt t - b.valAt t) by ring,
    show -a.valAt t + -b.valAt t - -h = -(a.valAt t + b.valAt t - h) by ring, listed_neg_iff]
  exact hs (single_opp hb)

private lemma pair_neg (hp : PairOK t b c h) : PairOK t b.opp c.opp (-h) := by
  simp only [PairOK, opp_eq, show oneF.opp = negF by decide, show negF.opp = oneF by decide,
    opp_f, neg_inj, show -b.valAt t - -c.valAt t = -(b.valAt t - c.valAt t) by ring,
    show -b.valAt t + -c.valAt t - -h = -(b.valAt t + c.valAt t - h) by ring,
    listed_neg_iff] at hp ⊢
  tauto

private lemma edges_neg {s : ℝ} (hs : Edges M t a b c e g s l) :
    Edges M t a.opp b.opp c.opp e.opp g.opp (-s) (-l) := by
  have hh : -l + -s = -(l+s) := by ring
  constructor
  · rw [show -l - -s = -(l-s) by ring]
    exact hs.two.imp listed_neg listed_neg
  · rw [hh]
    cases M
    · exact pair_neg hs.pair
    · exact sharp_neg hs.pair
  · rw [hh]; exact one_neg hs.singleC
  · rw [hh]; exact one_neg hs.singleE
  · rw [hh]; exact one_neg hs.singleG

private lemma pattern_neg (pat : Pattern M t a b c d e g r l h) :
    Pattern M t a.opp b.opp c.opp d.opp e.opp g.opp r (-l) (-h) := by
  refine ⟨?_, ?_, neg_ne_zero.mpr pat.nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have chk : ∀ f ∈ diffs M, f.opp ∈ diffs M := by cases M <;> decide +kernel
    change [a,b,c,d,e,g].map Form.opp ⊆ diffs M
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
  · simpa only [opp_f, neg_add] using edges_neg pat.edge

/- Replacing t by -t leaves the first four points fixed and interchanges
   the last two. The same values are now represented with flipped slopes. -/
private lemma flip_flip (x : Form) : x.flip.flip = x := by cases x; simp [Form.flip]

private lemma flip_eq (x y : Form) : x.flip = y ↔ x = y.flip :=
  ⟨fun h => by rw [← h, flip_flip], fun h => by rw [h, flip_flip]⟩

private lemma flip_f (x : Form) (t : ℝ) : x.flip.valAt (-t) = x.valAt t := by
  simp [Form.flip, Form.valAt]

private lemma clean_flip (ht : Clean t) : Clean (-t) := by
  have chk : ∀ x ∈ forbidden, x.flip.opp ∈ forbidden := by decide +kernel
  intro x hx h0
  apply ht _ (chk x hx)
  rw [opp_f, ← flip_f x.flip t, flip_flip, h0, neg_zero]

private lemma pool_flip (M : Bool) : ∀ x ∈ pool M, x.flip ∈ pool M := by
  cases M <;> decide +kernel

private lemma faithful_flip (faith : Faithful M t) : Faithful M (-t) := by
  intro x hx y hy hxy
  apply Function.LeftInverse.injective flip_flip
  apply faith _ (pool_flip M x hx) _ (pool_flip M y hy)
  rwa [← flip_f x.flip, ← flip_f y.flip, flip_flip, flip_flip]

private lemma listed_flip {z : ℝ} (hz : Listed M t z) : Listed M (-t) z := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x.flip, pool_flip M x hx, flip_f _ _⟩

private lemma listed_flip_iff (M : Bool) (t z : ℝ) : Listed M (-t) z ↔ Listed M t z :=
  ⟨fun h => by simpa only [neg_neg] using listed_flip h, listed_flip⟩

private lemma single_flip (M : Bool) (x : Form) : x.flip ∈ singles M ↔ x ∈ singles M := by
  have chk : ∀ d ∈ singles M, d.flip ∈ singles M := by cases M <;> decide +kernel
  exact ⟨fun h => by simpa only [flip_flip] using chk _ h, chk _⟩

private lemma edges_flip {s : ℝ} (hs : Edges M t a b c e g s l) :
    Edges M (-t) a.flip b.flip c.flip g.flip e.flip s l := by
  obtain ⟨two,pair,sc,se,sg⟩ := hs
  constructor <;>
    simp only [SingleOK, Sharp, PairOK, flip_eq, show oneF.flip = oneF by decide,
      show negF.flip = negF by decide, flip_f, single_flip, listed_flip_iff] at *
  · exact two
  · exact pair
  · exact sc
  · exact sg
  · exact se

private lemma pattern_flip (pat : Pattern M t a b c d e g r l h) :
    Pattern M (-t) a.flip b.flip c.flip d.flip g.flip e.flip r l h := by
  have perm : [a,b,c,d,g,e].Perm [a,b,c,d,e,g] :=
    .cons _ (.cons _ (.cons _ (.cons _ (.swap _ _ _))))
  refine ⟨?_, ?_, pat.nz, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have chk : ∀ f ∈ diffs M, f.flip ∈ diffs M := by cases M <;> decide +kernel
    change [a,b,c,d,g,e].map Form.flip ⊆ diffs M
    intro f hf
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
    exact chk y (pat.mem (perm.mem_iff.mp hy))
  · exact (perm.nodup_iff.mpr pat.nd).map
      (show Function.Injective Form.flip from Function.LeftInverse.injective flip_flip)
  · rw [flip_f]; exact pat.pa
  · rw [flip_f]; exact pat.pb
  · rw [flip_f]; exact pat.pc
  · rw [flip_f]; exact pat.pd
  · rw [flip_f]; exact pat.pg
  · rw [flip_f, neg_neg]; exact pat.pe
  · simp only [flip_f]
    rw [add_right_comm _ (g.valAt t) (e.valAt t)]
    exact edges_flip pat.edge

private lemma search_finds (ht : Clean t) (faith : Faithful M t)
    (pat : Pattern M t a b c d e g r l h) : anyCase M = true := by
  have cover : ∀ x ∈ diffs M, ∀ y ∈ diffs M,
      (x ∈ starts M ∧ ordered x y = true) ∨
      (x.opp ∈ starts M ∧ ordered x.opp y.opp = true) ∨
      (x.flip ∈ starts M ∧ ordered x.flip y.flip = true) ∨
      (x.opp.flip ∈ starts M ∧ ordered x.opp.flip y.opp.flip = true) := by
    cases M <;> decide +kernel
  rcases cover a (pat.mem (by simp)) b (pat.mem (by simp)) with
    ⟨ha,ho⟩|⟨ha,ho⟩|⟨ha,ho⟩|⟨ha,ho⟩
  · exact List.any_eq_true.mpr ⟨_, ha, pattern_detected ht faith pat ho⟩
  · exact List.any_eq_true.mpr ⟨_, ha, pattern_detected ht faith (pattern_neg pat) ho⟩
  · exact List.any_eq_true.mpr ⟨_, ha, pattern_detected (clean_flip ht) (faithful_flip faith)
      (pattern_flip pat) ho⟩
  · exact List.any_eq_true.mpr ⟨_, ha, pattern_detected (clean_flip ht) (faithful_flip faith)
      (pattern_flip (pattern_neg pat)) ho⟩

/- Chart 2 uses the second coordinate for the progression.
   Chart 3 uses the first coordinate. In either case x denotes the
   scale and t the ratio of the other coordinate to the scale. -/
def embed (M : Bool) (p : Form) : ℤ × ℤ × ℤ :=
  if M then (p.v, p.u, 0) else (p.u, p.v, 0)

def loc (m x t : ℝ) (u : Form) : ℝ := m+x*u.valAt t

structure Frame (M : Bool) (S : Finset ℝ) (m x t : ℝ) : Prop where
  nz : x ≠ 0
  mem : ∀ z, z ∈ S ↔ ∃ p ∈ pts M, loc m x t p = z
  faith : Faithful M t

private lemma decode {S : Finset ℝ} {m X Y e : ℝ}
    (hm : ∀ z, z ∈ S ↔ ∃ u ∈ (pts M).map (embed M),
      m+((u.1 : ℝ)*X + (u.2.1 : ℝ)*Y + (u.2.2 : ℝ)*e) = z)
    (hd : ∀ i ∈ (pts M).map (embed M), ∀ j ∈ (pts M).map (embed M),
      ∀ p ∈ (pts M).map (embed M), ∀ q ∈ (pts M).map (embed M),
      ((i.1 : ℝ)-j.1)*X + ((i.2.1 : ℝ)-j.2.1)*Y + ((i.2.2 : ℝ)-j.2.2)*e =
      ((p.1 : ℝ)-q.1)*X + ((p.2.1 : ℝ)-q.2.1)*Y + ((p.2.2 : ℝ)-q.2.2)*e →
      (i.1-j.1, i.2.1-j.2.1, i.2.2-j.2.2) = (p.1-q.1, p.2.1-q.2.1, p.2.2-q.2.2)) :
    let x := if M then Y else X
    let y := if M then X else Y
    Frame M S m x (y/x) := by
  intro x y
  have raw (i : Form) (hi : i ∈ pts M) (j : Form) (hj : j ∈ pts M)
      (p : Form) (hp : p ∈ pts M) (q : Form) (hq : q ∈ pts M)
      (eq : ((i.u : ℝ)-j.u)*x + ((i.v : ℝ)-j.v)*y =
        ((p.u : ℝ)-q.u)*x + ((p.v : ℝ)-q.v)*y) : i.sub j = p.sub q := by
    have h := hd _ (List.mem_map_of_mem (f := embed M) hi) _
      (List.mem_map_of_mem (f := embed M) hj) _ (List.mem_map_of_mem (f := embed M) hp) _
      (List.mem_map_of_mem (f := embed M) hq)
    cases M
    · simp only [x,y,embed,Bool.false_eq_true,↓reduceIte,Int.cast_zero,sub_self,zero_mul,
        add_zero,Prod.mk.injEq,and_true] at h eq
      exact congrArg₂ Form.mk (h eq).1 (h eq).2
    · simp only [x,y,embed,↓reduceIte,Int.cast_zero,sub_self,zero_mul,
        add_zero,Prod.mk.injEq,and_true] at h eq
      have z := h (by linarith only [eq])
      exact congrArg₂ Form.mk z.2 z.1
  have hx : x ≠ 0 := by
    intro ex
    have eq := raw oneF (by cases M <;> decide) zeroF (by cases M <;> decide)
      zeroF (by cases M <;> decide) zeroF (by cases M <;> decide)
      (by simp [oneF, zeroF, ex])
    exact (show oneF.sub zeroF ≠ zeroF.sub zeroF by decide) eq
  refine ⟨hx, ?_, ?_⟩
  · intro z
    rw [hm]
    have he (u : Form) : m + (((embed M u).1 : ℝ)*X + ((embed M u).2.1 : ℝ)*Y +
        ((embed M u).2.2 : ℝ)*e) = loc m x (y/x) u := by
      cases M <;> simp [x, y, embed, loc, Form.valAt] at hx ⊢ <;> field_simp
      all_goals ring
    constructor
    · rintro ⟨u,hu,eq⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
      exact ⟨p,hp,(he p).symm.trans eq⟩
    · rintro ⟨u,hu,eq⟩
      exact ⟨embed M u,List.mem_map_of_mem hu,(he u).trans eq⟩
  · have cover : ∀ f ∈ pool M, ∃ i ∈ pts M, ∃ j ∈ pts M, i.sub j = f := by
      cases M <;> decide +kernel
    intro f hf g hg eq
    obtain ⟨i,hi,j,hj,rfl⟩ := cover f hf
    obtain ⟨p,hp,q,hq,rfl⟩ := cover g hg
    apply raw i hi j hj p hp q hq
    simp only [Form.sub, Form.valAt, Int.cast_sub] at eq
    field_simp at eq
    linarith only [eq]

variable {S : Finset ℝ} {m x : ℝ}

private lemma Frame.point (fr : Frame M S m x t) {p : Form} (hp : p ∈ pts M) :
    loc m x t p ∈ S := (fr.mem _).mpr ⟨p,hp,rfl⟩

private lemma Frame.clean (fr : Frame M S m x t) : Clean t := by
  have table : ∀ f ∈ forbidden, ∃ u ∈ pool M, ∃ v ∈ pool M, u ≠ v ∧ u.sub v = f := by
    cases M <;> decide +kernel
  intro f hf zero
  obtain ⟨u,hu,v,hv,ne,rfl⟩ := table f hf
  rw [sub_f] at zero
  exact ne (fr.faith u hu v hv (sub_eq_zero.mp zero))

private lemma Frame.diff (fr : Frame M S m x t) {u v : ℝ} (hu : u ∈ S) (hv : v ∈ S) :
    Listed M t ((v-u)/x) := by
  have table : ∀ p ∈ pts M, ∀ q ∈ pts M, p.sub q ∈ pool M := by
      cases M <;> decide +kernel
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

/- Chart 2 has at most two internal sources for any step. In chart 3
   only the two unit steps can have more. -/
private lemma small_count (fr : Frame M S m x t) {d : Form} (hd : d ∈ diffs M)
    (few : M = true ∨ (d ≠ oneF ∧ d ≠ negF)) :
    (S.filter fun z => z+x*d.valAt t ∈ S).card ≤ 2 := by
  have table : ∀ k ∈ diffs M, M = true ∨ (k ≠ oneF ∧ k ≠ negF) →
      ∃ p ∈ pts M, ∃ q ∈ pts M, ∀ i ∈ pts M, ∀ j ∈ pts M,
        j.sub i = k → i = p ∨ i = q := by
    cases M <;> decide +kernel
  have closed : ∀ i ∈ pts M, ∀ j ∈ pts M, j.sub i ∈ pool M := by
    cases M <;> decide +kernel
  obtain ⟨p,_,q,_,cover⟩ := table d hd few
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

private lemma third_hit (fr : Frame M S m x t) {d : Form} (hd : d ∈ diffs M)
    (few : M = true ∨ (d ≠ oneF ∧ d ≠ negF)) (A B : ℝ)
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
  exact absurd (hits.trans ((card_le_card sub).trans (small_count fr hd few))) (by decide)

private lemma single_count (fr : Frame M S m x t) {d : Form} (hd : d ∈ singles M) :
    (S.filter fun z => z+x*d.valAt t ∈ S).card ≤ 1 := by
  have table : ∀ k ∈ singles M, ∃ p ∈ pts M, ∀ i ∈ pts M, ∀ j ∈ pts M,
      j.sub i = k → i = p := by cases M <;> decide +kernel
  have closed : ∀ i ∈ pts M, ∀ j ∈ pts M, j.sub i ∈ pool M := by
    cases M <;> decide +kernel
  have sub : ∀ k ∈ singles M, k ∈ pool M := by cases M <;> decide +kernel
  obtain ⟨p,_,cover⟩ := table d hd
  have inc : (S.filter fun z => z+x*d.valAt t ∈ S) ⊆ {loc m x t p} := by
    intro z hz
    obtain ⟨hs,hs'⟩ := mem_filter.mp hz
    obtain ⟨i,hi,rfl⟩ := (fr.mem _).mp hs
    obtain ⟨j,hj,h⟩ := (fr.mem _).mp hs'
    have he : (j.sub i).valAt t = d.valAt t := by
      rw [sub_f]
      apply mul_left_cancel₀ fr.nz
      unfold loc at h
      linarith only [h]
    rw [cover i hi j hj (fr.faith _ (closed i hi j hj) _ (sub d hd) he)]
    exact mem_singleton_self _
  exact (card_le_card inc).trans (by simp)

/- If just one internal source is possible, deleting either of the
   two exterior incidences would leave at most two sources in all. -/
private lemma both_hits {A B z : ℝ}
    (one : (S.filter fun u => u+z ∈ S).card ≤ 1)
    (three : 3 ≤ ((insert A S).filter fun u => u+z ∈ insert B S).card) :
    A+z ∈ S ∧ B-z ∈ S := by
  have impossible (a : ℝ) (sub : ((insert A S).filter fun u => u+z ∈ insert B S) ⊆
      insert a (S.filter fun u => u+z ∈ S)) : False := by
    have le := three.trans ((card_le_card sub).trans (card_insert_le _ _))
    omega
  constructor
  · by_contra ha
    apply impossible (B-z)
    intro u hu
    simp only [mem_filter, mem_insert] at hu ⊢
    rcases hu.2 with e|hs
    · exact .inl (eq_sub_iff_add_eq.mpr e)
    · exact .inr ⟨hu.1.resolve_left (by rintro rfl; contradiction),hs⟩
  · by_contra hb
    apply impossible A
    intro u hu
    simp only [mem_filter, mem_insert] at hu ⊢
    rcases hu.1 with rfl|hs
    · exact .inl rfl
    exact .inr ⟨hs,hu.2.resolve_left (fun e => hb ((eq_sub_iff_add_eq.mpr e) ▸ hs))⟩

private lemma Frame.delta (fr : Frame M S m x t) {u v z : ℝ} (hu : u ∈ S) (hv : v ∈ S)
    (he : v-u = z*x) : Listed M t z := by
  rw [← (div_eq_iff fr.nz).mpr he]
  exact fr.diff hu hv

private lemma single_edges (fr : Frame M S m x t) {A B s : ℝ} (hs : (B-A)/x = s)
    (hb : 3 ≤ ((insert A S).filter fun z => z+x*b.valAt t ∈ insert B S).card) :
    SingleOK M t b s := by
  intro one
  obtain ⟨hu,hv⟩ := both_hits (single_count fr one) hb
  have eq := (div_eq_iff fr.nz).mp hs
  exact fr.delta hv hu (by linarith only [eq])

/- In chart 2, when b has a unique internal source, both exterior
   hits for b can be compared with the required exterior hit for a. -/
private lemma sharp_edges (fr : Frame true S m x t) {A B s : ℝ} (hs : (B-A)/x = s)
    (ma : a ∈ diffs true)
    (ha : 3 ≤ ((insert A S).filter fun z => z+x*a.valAt t ∈ insert B S).card)
    (hb : 3 ≤ ((insert A S).filter fun z => z+x*b.valAt t ∈ insert B S).card) :
    Sharp t a b s := by
  intro one
  obtain ⟨hu,hv⟩ := both_hits (single_count fr one) hb
  have eq := (div_eq_iff fr.nz).mp hs
  rcases third_hit fr ma (.inl rfl) A B ha with h|h|h
  · exact .inl (h.trans hs)
  · exact .inr ⟨fr.delta hu h (by ring),fr.delta hv h (by linarith only [eq])⟩
  · exact .inr ⟨fr.delta h hv (by ring),fr.delta h hu (by linarith only [eq])⟩

/- In chart 3, compare two exterior hits. Subtract the steps if the
   hits share an endpoint. Otherwise add them and subtract the distance
   between the extra endpoints. -/
private lemma pair_edges (fr : Frame false S m x t) {A B s : ℝ} (hs : (B-A)/x = s)
    (mb : b ∈ diffs false) (mc : c ∈ diffs false)
    (hb : 3 ≤ ((insert A S).filter fun z => z+x*b.valAt t ∈ insert B S).card)
    (hc : 3 ≤ ((insert A S).filter fun z => z+x*c.valAt t ∈ insert B S).card) :
    PairOK t b c s := by
  have eq := (div_eq_iff fr.nz).mp hs
  by_cases b1 : b = oneF
  · exact .inl b1
  by_cases b2 : b = negF
  · exact .inr (.inl b2)
  by_cases c1 : c = oneF
  · exact .inr (.inr (.inl c1))
  by_cases c2 : c = negF
  · exact .inr (.inr (.inr (.inl c2)))
  refine .inr (.inr (.inr (.inr ?_)))
  rcases third_hit fr mb (.inr ⟨b1,b2⟩) A B hb with he|he
  · exact .inl (he.trans hs)
  rcases third_hit fr mc (.inr ⟨c1,c2⟩) A B hc with hf|hf
  · exact .inr (.inl (hf.trans hs))
  refine .inr (.inr ?_)
  rcases he with he|he <;> rcases hf with hf|hf
  · exact .inl (fr.delta hf he (by ring))
  · exact .inr (fr.delta hf he (by linarith only [eq]))
  · exact .inr (fr.delta he hf (by linarith only [eq]))
  · exact .inl (fr.delta he hf (by ring))

private lemma edge_conditions (fr : Frame M S m x t) (A B L s : ℝ)
    (hs : (B-A)/x = L/x+s)
    (two : 2 ≤ ((insert A S).filter fun z => z+L ∈ insert B S).card)
    (ma : a ∈ diffs M) (mb : b ∈ diffs M) (mc : c ∈ diffs M)
    (ha : 3 ≤ ((insert A S).filter fun z => z+x*a.valAt t ∈ insert B S).card)
    (hb : 3 ≤ ((insert A S).filter fun z => z+x*b.valAt t ∈ insert B S).card)
    (hc : 3 ≤ ((insert A S).filter fun z => z+x*c.valAt t ∈ insert B S).card)
    (he : 3 ≤ ((insert A S).filter fun z => z+x*e.valAt t ∈ insert B S).card)
    (hg : 3 ≤ ((insert A S).filter fun z => z+x*g.valAt t ∈ insert B S).card) :
    Edges M t a b c e g s (L/x) := by
  have eq := (div_eq_iff fr.nz).mp hs
  have leq := div_mul_cancel₀ L fr.nz
  refine ⟨?_,?_,single_edges fr hs hc,single_edges fr hs he,single_edges fr hs hg⟩
  · rcases two_hits A B L two with ⟨u,hu,hv⟩|⟨hu,hv⟩
    · exact .inl (fr.delta hu hv (by linarith only [leq]))
    · exact .inr (fr.delta hv hu (by linarith only [eq,leq]))
  · cases M
    · exact pair_edges fr hs mb mc hb hc
    · exact sharp_edges fr hs ma ha hb

/- Normalized coordinates satisfy (r-z)(F(z)+l) = h. Keeping the
   identity in product form avoids any division by a possible pole. -/
private lemma select_form (fr : Frame M S m x t) {C : Finset ℝ}
    {K L : ℝ} {f : ℝ → ℝ} (no : 0 ∉ C) (internal : ∀ y ∈ C, ∃ u ∈ S, u+y ∈ S)
    (image : S.image f = C) (rule : ∀ z ∈ S, z*(f z+L) = K*f z)
    (i : Form) (hi : i ∈ pts M) :
    ∃ d ∈ diffs M, f (loc m x t i) = x*d.valAt t ∧
      ((K-m)/x - i.valAt t)*(d.valAt t+L/x) = K*L/x^2 := by
  have hz := fr.point hi
  have hc : f (loc m x t i) ∈ C := image ▸ mem_image_of_mem f hz
  obtain ⟨u,hu,hu'⟩ := internal _ hc
  obtain ⟨d,hd,he⟩ := fr.diff hu hu'
  rw [add_sub_cancel_left, eq_div_iff fr.nz, mul_comm] at he
  have h : d ∈ diffs M := by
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

private lemma image_data (fr : Frame M S m x t) {C : Finset ℝ} {f : ℝ → ℝ}
    (image : S.image f = C) (card : C.card = 6)
    (ha : f (loc m x t ⟨-step M,0⟩) = x*a.valAt t)
    (hb : f (loc m x t zeroF) = x*b.valAt t)
    (hc : f (loc m x t ⟨step M,0⟩) = x*c.valAt t)
    (hd : f (loc m x t ⟨extra M,0⟩) = x*d.valAt t)
    (he : f (loc m x t ⟨0,1⟩) = x*e.valAt t)
    (hg : f (loc m x t ⟨0,-1⟩) = x*g.valAt t) :
    [a,b,c,d,e,g].Nodup ∧
    C.sum id = x*(a.valAt t + b.valAt t + c.valAt t + d.valAt t + e.valAt t + g.valAt t) := by
  let out := fun u : Form => x*u.valAt t
  let values := [a,b,c,d,e,g].map out
  have eq : values.toFinset = C := by
    ext z
    rw [← image, mem_image, List.mem_toFinset]
    have repr : (∃ y ∈ S, f y = z) ↔ ∃ i ∈ pts M, f (loc m x t i) = z := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        obtain ⟨u,hu,rfl⟩ := (fr.mem y).mp hy
        exact ⟨u,hu,rfl⟩
      · rintro ⟨u,hu,hu'⟩
        exact ⟨_,fr.point hu,hu'⟩
    have mapped : values = (pts M).map (fun i => f (loc m x t i)) := by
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

private lemma realized (fr : Frame M S m x t) {C : Finset ℝ} {K L : ℝ} {f : ℝ → ℝ}
    (card : C.card = 6) (no : 0 ∉ C) (internal : ∀ y ∈ C, ∃ u ∈ S, u+y ∈ S)
    (nz : L ≠ 0) (image : S.image f = C) (rule : ∀ z ∈ S, z*(f z+L) = K*f z)
    (A B : ℝ) (shift : B-A = L+C.sum id)
    (two : 2 ≤ ((insert A S).filter fun z => z+L ∈ insert B S).card)
    (many : ∀ y ∈ C, 3 ≤ ((insert A S).filter fun z => z+y ∈ insert B S).card) :
    anyCase M = true := by
  have pick := select_form fr no internal image rule
  obtain ⟨a,ma,ha,pa⟩ := pick ⟨-step M,0⟩ (by simp [pts])
  obtain ⟨b,mb,hb,pb⟩ := pick zeroF (by simp [pts])
  obtain ⟨c,mc,hc,pc⟩ := pick ⟨step M,0⟩ (by simp [pts])
  obtain ⟨d,md,hd,pd⟩ := pick ⟨extra M,0⟩ (by simp [pts])
  obtain ⟨e,me,he,pe⟩ := pick ⟨0,1⟩ (by simp [pts])
  obtain ⟨g,mg,hg,pg⟩ := pick ⟨0,-1⟩ (by simp [pts])
  obtain ⟨nd,total⟩ := image_data fr image card ha hb hc hd he hg
  have hits {p u : Form} (hp : p ∈ pts M) (eq : f (loc m x t p) = x*u.valAt t) :
      3 ≤ ((insert A S).filter fun z => z+x*u.valAt t ∈ insert B S).card := by
    apply many
    rw [← eq, ← image]
    exact mem_image_of_mem f (fr.point hp)
  have span : (B-A)/x = L/x +
      (a.valAt t + b.valAt t + c.valAt t + d.valAt t + e.valAt t + g.valAt t) := by
    rw [shift,total]
    have hx := fr.nz
    field_simp
  have inc := edge_conditions fr A B L _ span two ma mb mc
    (hits (by simp [pts]) ha) (hits (by simp [pts]) hb) (hits (by simp [pts]) hc)
    (hits (by simp [pts]) he) (hits (by simp [pts]) hg)
  have pat : Pattern M t a b c d e g ((K-m)/x) (L/x) (K*L/x^2) := by
    refine ⟨?_,nd,div_ne_zero nz fr.nz,?_,?_,?_,?_,?_,?_,inc⟩
    · simp [List.cons_subset,ma,mb,mc,md,me,mg]
    · simpa [Form.valAt] using pa
    · simpa only [zero_f,sub_zero] using pb
    · simpa [Form.valAt] using pc
    · simpa [Form.valAt] using pd
    · simpa [Form.valAt] using pe
    · simpa [Form.valAt] using pg
  exact search_finds fr.clean fr.faith pat

end PlanarPairs

open PlanarPairs

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro S C _ card no internal L K nz _ f image _ rule A B _ _ shift
    augA augB two _ many chart
  obtain ⟨q,hq,X,Y,e,m,hm,hd⟩ := chart
  let order2 : List Form := [zeroF,⟨0,1⟩,oneF,⟨2,0⟩,⟨0,-1⟩,⟨-2,0⟩]
  let order3 : List Form := [zeroF,oneF,⟨0,1⟩,⟨2,0⟩,⟨0,-1⟩,negF]
  change q ∈ [order2.map (embed true), order3.map (embed false)] at hq
  rw [List.mem_cons, List.mem_singleton] at hq
  rcases hq with rfl|rfl
  · have perm : (order2.map (embed true)).Perm ((pts true).map (embed true)) := by
      dsimp only [order2]
      decide +kernel
    simp only [perm.mem_iff] at hm hd
    have fr := decode (M := true) hm hd
    have hs := realized fr card no internal nz image rule A B shift two (fun z hz => (many z hz).2.1)
    exact (by decide : true ≠ false) (hs.symm.trans (search_empty true))
  · have perm : (order3.map (embed false)).Perm ((pts false).map (embed false)) := by
      dsimp only [order3]
      decide +kernel
    simp only [perm.mem_iff] at hm hd
    have fr := decode (M := false) hm hd
    have hs := realized fr card no internal nz image rule A B shift two (fun z hz => (many z hz).2.1)
    exact (by decide : true ≠ false) (hs.symm.trans (search_empty false))
