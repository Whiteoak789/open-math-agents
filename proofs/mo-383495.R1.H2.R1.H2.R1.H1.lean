import OMAReductions.R_mo_383495_R1_H2_R1_H2_R1

-- Step mo-383495.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-383495.R1.H2.R1.H2.R1
-- Credit: @Cube-Oakley
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 600 → ¬ IsPrimePow n → ∃ q : ℕ, q.Prime ∧ 2*q < n*(n+3) ∧ Irreducible (X^n-X-1 : (ZMod q)[X])

-- Source: https://mathoverflow.net/questions/383495 (Zhi-Wei Sun)
-- Source: https://oeis.org/A223934/b223934.txt (Sun's prime choices through n = 500)
/-!
# The trinomial X^n - X - 1 for degrees 301 through 600 that are not prime powers

For each of the 249 such degrees n we give a prime p < n(n+3)/2 and the inverse W,
written in base p, of the product of X^(p^i) - X for 1 ≤ i ≤ n/2 modulo X^n - X - 1.
An irreducible factor of degree i in that range would make the product vanish in its
root field. The kernel checks primality, the strict bound and the inverse identity.
Prime powers in the interval are excluded by an explicit factorization p^k.

The packed arithmetic and the Frobenius test are reused from accepted proofs on the
same problem (namespace renamed). Certificates for odd degrees from 309 on and for
degrees 301 through 306 are reused from those proofs (103 in all); the other 146 were
computed with FLINT. Above n = 500 we use the least prime found by FLINT.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-383495.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean#L31-L730 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-383495.R2.H2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-383495.R2.H2.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-383495.R2.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Credit: @mjkang-estrella for the packed arithmetic, Frobenius test and interval assembly.
-- Credit: the authors of the later odd-interval proofs for the single fold and the
-- narrower digit layout.
-- Credit: @jarrettbranch for the formalization of the original question.


open Polynomial Finset
namespace CubeOakleyMo383495

/-- A bound on the number of digits and on each digit. -/
structure Small (l h : ℕ) (f : ℕ[X]) : Prop where
  zero : ∀ i, l ≤ i → f.coeff i = 0
  bd : ∀ i, f.coeff i ≤ h

variable {l m h k b : ℕ} {f g : ℕ[X]}

theorem Small.mono (hf : Small l h f) (hl : l ≤ m) (hh : h ≤ k) : Small m k f :=
  ⟨fun i hi => hf.zero i (hl.trans hi), fun i => (hf.bd i).trans hh⟩

theorem Small.add (hf : Small l h f) (hg : Small m k g) :
    Small (max l m) (h+k) (f+g) := by
  constructor
  · intro i hi
    rw [coeff_add, hf.zero i (by omega), hg.zero i (by omega), add_zero]
  · intro i
    rw [coeff_add]
    exact Nat.add_le_add (hf.bd i) (hg.bd i)

set_option maxHeartbeats 1500000 in
theorem Small.mul (hf : Small l h f) (hg : Small m k g) :
    Small (l+m-1) ((l+m)*h*k) (f*g) := by
  have hz : ∀ i, l+m-1 ≤ i → (f*g).coeff i = 0 := by
    intro i hi
    rw [coeff_mul]
    apply sum_eq_zero
    rintro ⟨u,v⟩ huv
    change f.coeff u * g.coeff v = 0
    have he : u+v=i := by simpa using huv
    by_cases h1 : l ≤ u
    · rw [hf.zero u h1, zero_mul]
    · rw [hg.zero v (by omega), mul_zero]
  refine ⟨hz, ?_⟩
  intro i
  by_cases hc : i < l+m-1
  · rw [coeff_mul]
    calc
      _ ≤ ∑ _a ∈ Finset.HasAntidiagonal.antidiagonal i, h*k :=
        sum_le_sum fun t _ => Nat.mul_le_mul (hf.bd _) (hg.bd _)
      _ = (i+1)*(h*k) := by simp
      _ ≤ (l+m)*h*k := by rw [Nat.mul_assoc (l+m)];exact Nat.mul_le_mul_right _ (by omega)
  · rw [hz i (by omega)]
    omega

theorem Small.tail (hf : Small (l+1) h f) : Small l h (divX f) := by
  constructor
  · intro i hi
    rw [coeff_divX, hf.zero _ (by omega)]
  · intro i
    rw [coeff_divX]
    exact hf.bd _

theorem Small.nil (hf : Small 0 h f) : f = 0 := by
  ext i
  rw [hf.zero _ (Nat.zero_le i), coeff_zero]

theorem horner (b : ℕ) (f : ℕ[X]) :
    f.eval b = f.coeff 0 + b * (divX f).eval b := by
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using
    (congrArg (eval b) (X_mul_divX_add f)).symm

theorem Small.pack_lt (hf : Small l h f) (hb : h < b) : f.eval b < b^l := by
  induction l generalizing f with
  | zero => simp [hf.nil]
  | succ l ih =>
    rw [horner, pow_succ']
    calc
      _ < b + b * (divX f).eval b := Nat.add_lt_add_right ((hf.bd _).trans_lt hb) _
      _ = b * ((divX f).eval b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (ih hf.tail)

noncomputable def top : ℕ → ℕ[X] → ℕ[X]
  | 0, f => f
  | n+1, f => top n (divX f)
noncomputable def low : ℕ → ℕ[X] → ℕ[X]
  | 0, _ => 0
  | n+1, f => X * low n (divX f) + C (f.coeff 0)

theorem coeff_top (d i : ℕ) (f : ℕ[X]) : (top d f).coeff i = f.coeff (i+d) := by
  induction d generalizing f with
  | zero => simp [top]
  | succ k ih => simp [top, ih, Nat.add_assoc]

theorem coeff_low (d i : ℕ) (f : ℕ[X]) :
    (low d f).coeff i = if i<d then f.coeff i else 0 := by
  induction d generalizing f i with
  | zero => simp [low]
  | succ k ih =>
    cases i with
    | zero => simp [low]
    | succ i => simp [low, ih]

theorem split_poly (d : ℕ) (f : ℕ[X]) : low d f + top d f * X ^ d = f := by
  ext i
  rw [coeff_add, coeff_low, coeff_mul_X_pow', coeff_top]
  split_ifs <;> first | omega | simp_all [Nat.sub_add_cancel]

theorem Small.low' (hf : Small l h f) (d : ℕ) : Small d h (low d f) := by
  constructor
  · intro i hi
    rw [coeff_low, if_neg (not_lt.mpr hi)]
  · intro i
    rw [coeff_low]
    split
    exacts [hf.bd _, Nat.zero_le _]

theorem Small.top' (hf : Small l h f) (d : ℕ) : Small (l-d) h (top d f) := by
  constructor
  · intro i hi
    rw [coeff_top, hf.zero _ (by omega)]
  · intro i
    rw [coeff_top]
    exact hf.bd _

set_option maxHeartbeats 1500000 in
theorem Small.pack_split (hf : Small l h f) (hb : h < b) (d : ℕ) :
    f.eval b / b^d = (top d f).eval b ∧ f.eval b % b^d = (low d f).eval b := by
  have he := congrArg (eval b) (split_poly d f).symm
  simp only [eval_add, eval_mul, eval_pow, eval_X] at he
  rw [he, Nat.mul_comm ((top d f).eval b), Nat.add_mul_div_left _ _ (pow_pos (Nat.zero_lt_of_lt hb) _),
    Nat.div_eq_of_lt ((hf.low' d).pack_lt hb), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((hf.low' d).pack_lt hb), Nat.zero_add]
  exact ⟨rfl,rfl⟩

def dig (b z i : ℕ) : ℕ := z / b^i % b

theorem Small.dig_eq (hf : Small l h f) (hb : h < b) (i : ℕ) :
    dig b (f.eval b) i = f.coeff i := by
  rw [dig,(hf.pack_split hb i).1,horner,Nat.add_mul_mod_self_left,coeff_top,zero_add,
    Nat.mod_eq_of_lt ((hf.bd _).trans_lt hb)]

end CubeOakleyMo383495

open Polynomial
namespace CubeOakleyMo383495

def half (d : ℕ) := 2^d
def width (d : ℕ) := (d + 17) / 2
def lane (d : ℕ) := 2^(width d)
def radix (d : ℕ) := 2^(d + width d)
def blocks (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => lane d - 1 + radix d * blocks d m

theorem rad_eq (d : ℕ) : radix d = half d * lane d := by
  simp [radix, half, lane, pow_add]
theorem half_pos (d : ℕ) : 0 < half d := pow_pos (by decide) _
theorem half_le (d : ℕ) : half d ≤ radix d := by
  rw [rad_eq]
  exact Nat.le_mul_of_pos_right _ (show 0 < lane d from pow_pos (by decide) _)
theorem lane_le (d : ℕ) : lane d ≤ radix d := by
  rw [rad_eq]
  exact Nat.le_mul_of_pos_left _ (half_pos _)

set_option maxHeartbeats 1500000 in
theorem mask_digit {u : ℕ} (d v z : ℕ) (hu : u < radix d) :
    ((u + radix d*v) / half d &&& (lane d - 1 + radix d*z)) =
    u / half d + radix d * ((v / half d) &&& z) := by
  have hd := half_pos d
  have hh := half_le d
  have hl := lane_le d
  have hb : 0 < radix d := hd.trans_le hh
  let Y := (u + radix d*v) / half d
  have h1 : Y / radix d = v / half d := by
    dsimp [Y]
    rw [Nat.div_div_eq_div_mul, mul_comm (half d), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hu, zero_add]
  have h0 : Y % lane d = u / half d := by
    have ht : u / half d < lane d :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [rad_eq, mul_comm] at hu)
    dsimp [Y]
    rw [rad_eq, mul_assoc, Nat.add_mul_div_left _ _ hd,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  let Z := lane d - 1 + radix d*z
  have hZ0 : Z % radix d = lane d-1 := by
    dsimp [Z]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hZ1 : Z / radix d = z := by
    dsimp [Z]
    rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (Y &&& Z) % radix d = u / half d := by
    rw [show (Y &&& Z) % radix d = Y % radix d &&& Z % radix d from Nat.and_mod_two_pow, hZ0]
    change (Y % radix d &&& 2^(width d)-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by
      change lane d ∣ radix d
      rw [rad_eq]
      exact dvd_mul_left _ _)]
    exact h0
  have h3 : (Y &&& Z) / radix d = (v / half d &&& z) := by
    rw [show (Y &&& Z) / radix d = Y / radix d &&& Z / radix d from Nat.and_div_two_pow, hZ1, h1]
  exact (Nat.mod_add_div (Y &&& Z) (radix d)).symm.trans (by rw [h2, h3])

set_option maxHeartbeats 1500000 in
theorem approx {p D t : ℕ} (hp : 0 < p) (ht : t < D) :
    let q := t * (D/p) / D
    p * q ≤ t ∧ t < p*q + 2*p := by
  have hd : 0 < D := by omega
  let w := D/p
  let q := t*w/D
  have hq : q*D ≤ t*w := Nat.div_mul_le_self _ _
  have hq' : t*w < (q+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hw : w*p ≤ D := Nat.div_mul_le_self _ _
  have hw' : D < (w+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  change p*q ≤ t ∧ t < p*q+2*p
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hd
    calc p*q*D = q*D*p := by ring
         _ ≤ t*w*p := Nat.mul_le_mul_right _ hq
         _ = t*(w*p) := mul_assoc _ _ _
         _ ≤ t*D := Nat.mul_le_mul_left _ hw
  · apply Nat.lt_of_mul_lt_mul_right (a := D)
    calc
      t*D ≤ t*((w+1)*p) := Nat.mul_le_mul_left _ hw'.le
      _ = (t*w+t)*p := by ring
      _ < ((q+1)*D+D)*p := Nat.mul_lt_mul_of_pos_right (Nat.add_lt_add hq' ht) hp
      _ = (p*q+2*p)*D := by ring

def tidy (d l p z : ℕ) : ℕ :=
  z - p * ((z * (half d / p) / half d) &&& blocks d l)

noncomputable def red (p : ℕ) (f : ℕ[X]) : (ZMod p)[X] :=
  f.map (Nat.castRingHom (ZMod p))

set_option maxHeartbeats 1500000 in
theorem tidy_ok {p d l h : ℕ} {f : ℕ[X]} (hp : 0 < p)
    (hw : half d / p ≤ lane d) (hh : h < half d) (hf : Small l h f) :
    ∃ r : ℕ[X], Small l (2*p) r ∧
      tidy d l p (f.eval (radix d)) = r.eval (radix d) ∧ red p r = red p f := by
  induction l generalizing f with
  | zero =>
    exact ⟨0,⟨by simp,by simp⟩,by simp [hf.nil,tidy],by rw [hf.nil]⟩
  | succ l ih =>
    obtain ⟨s, hs, he, hm⟩ := ih hf.tail
    let t := f.coeff 0
    let w := half d / p
    let q := t*w/half d
    have ht : t < half d := (hf.bd _).trans_lt hh
    have hq : p*q ≤ t ∧ t < p*q+2*p := approx hp ht
    have hu : t*w < radix d := by
      rw [rad_eq]
      exact Nat.mul_lt_mul_of_lt_of_le ht hw (show 0 < lane d from pow_pos (by decide) _)
    refine ⟨X*s + C (t-p*q), ⟨?_,?_⟩, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => omega
      | succ i => simp [hs.zero i (by omega)]
    · intro i
      cases i with
      | zero => simp;omega
      | succ i => simpa using hs.bd i
    · rw [tidy,horner,blocks,add_mul,Nat.mul_assoc (radix d),mask_digit _ _ _ hu,
        eval_add,eval_mul,eval_X,eval_C,← he,tidy]
      have hv : p * ((divX f).eval (radix d) * (half d / p) / half d &&& blocks d l)
          ≤ (divX f).eval (radix d) := by
        let a := (divX f).eval (radix d)
        have hz : p * (a*w/half d) ≤ a := by
          apply Nat.le_of_mul_le_mul_right _ (half_pos d)
          rw [Nat.mul_assoc]
          calc
            _ ≤ p*(a*w) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
            _ = a*(w*p) := by ring
            _ ≤ a * half d := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
        exact (Nat.mul_le_mul_left p Nat.and_le_left).trans hz
      rw [mul_add p, mul_left_comm p (radix d), Nat.mul_sub (radix d)]
      have hvm := Nat.mul_le_mul_left (radix d) hv
      change t + _ - (p * q + _) = _
      omega
    · have ht' : ((t-p*q : ℕ) : ZMod p) = (t : ZMod p) := by
        rw [Nat.cast_sub hq.1]
        simp
      calc
        _ = X * red p s + C (t : ZMod p) := by
          simp [red]
          simpa using congrArg (C : ZMod p →+* (ZMod p)[X]) ht'
        _ = red p f := by
          rw [hm]
          simpa [red,t] using congrArg (red p) (X_mul_divX_add f)

end CubeOakleyMo383495


open Polynomial
namespace CubeOakleyMo383495

variable {p n l h : ℕ} {f g : ℕ[X]}

@[simp] theorem red_coeff (p : ℕ) (f : ℕ[X]) (i : ℕ) :
    (red p f).coeff i = (f.coeff i : ZMod p) := by simp [red]

/-- Multiplication by X shifts the coefficient bound by one place. -/
theorem Small.mulX (hf : Small l h f) : Small (l+1) h (f*X) := by
  constructor
  · rintro (_|i) hi
    · omega
    · rw [coeff_mul_X, hf.zero i (by omega)]
  · rintro (_|i)
    · simp
    · rw [coeff_mul_X]; exact hf.bd _

structure Spec where
  n : ℕ
  p : ℕ
  d : ℕ

def pbound (n p : ℕ) := (n+n)*(2*p)*(2*p)
def tbound (n p : ℕ) := pbound n p + pbound n p + pbound n p

structure Good (c : Spec) (A : ℕ[X]) : Prop where
  hn : 1 < c.n
  hp : c.p.Prime
  room : tbound c.n c.p < half c.d
  fit : half c.d / c.p ≤ lane c.d
  roomXY : 2*c.p < radix c.d
  tri : red c.p A = -(X^c.n-X-1)

/-- Split P = L + X^n Q. The single fold L + X Q + Q has degree less than n. -/
def times (c : Spec) (x y : ℕ) : ℕ :=
  let k := (c.d + width c.d)*c.n
  let P := x*y
  let Q := P >>> k
  tidy c.d c.n c.p ((P &&& (2^k - 1)) + (Q <<< (c.d + width c.d)) + Q)

theorem times_eq (c : Spec) (x y : ℕ) :
    times c x y = tidy c.d c.n c.p (x*y % (radix c.d)^c.n +
      (x*y / (radix c.d)^c.n)*(radix c.d) + x*y / (radix c.d)^c.n) := by
  simp only [times, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq_mul_pow, radix]
  simp only [pow_mul]

variable {c : Spec} {A : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem Good.mul_ok (hc : Good c A)
    (hf : Small c.n (2*c.p) f) (hg : Small c.n (2*c.p) g) :
    ∃ r q : ℕ[X], Small c.n (2*c.p) r ∧
      times c (f.eval (radix c.d)) (g.eval (radix c.d)) = r.eval (radix c.d) ∧
      red c.p r = red c.p f * red c.p g + red c.p q * red c.p A := by
  let b := radix c.d
  let P := f*g
  let Q := top c.n P
  let L := low c.n P
  let T := L + Q*X + Q
  have hn := hc.hn
  have hP : Small (c.n+c.n-1) (pbound c.n c.p) P := hf.mul hg
  have hQ : Small (c.n-1) (pbound c.n c.p) Q :=
    (hP.top' c.n).mono (by omega) le_rfl
  have hT : Small c.n (tbound c.n c.p) T :=
    (((hP.low' c.n).add hQ.mulX).add hQ).mono (by omega) le_rfl
  have hb : pbound c.n c.p < b := by
    have hb' : tbound c.n c.p < b := hc.room.trans_le (half_le _)
    unfold tbound at hb'
    omega
  have e : times c (f.eval b) (g.eval b) = tidy c.d c.n c.p (T.eval b) := by
    rw [times_eq]
    change tidy c.d c.n c.p (f.eval b*g.eval b % b^c.n +
      (f.eval b*g.eval b / b^c.n)*b + f.eval b*g.eval b / b^c.n) = _
    rw [← eval_mul, (hP.pack_split hb c.n).1, (hP.pack_split hb c.n).2]
    simp only [T,L,Q,P,eval_add,eval_mul,eval_X]
  obtain ⟨r,hr,he,hm⟩ := tidy_ok hc.hp.pos hc.fit hc.room hT
  refine ⟨r,Q,hr,e.trans he,?_⟩
  have hs : red c.p L + red c.p Q * X^c.n = red c.p f * red c.p g := by
    simpa only [red,L,Q,P,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X] using
      congrArg (red c.p) (split_poly c.n P)
  rw [hm,hc.tri,← hs]
  simp only [red,T,Polynomial.map_add,Polynomial.map_mul,map_X]
  ring
end CubeOakleyMo383495


open Polynomial
namespace CubeOakleyMo383495

def xp (c : Spec) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => x
  | t+1, e =>
    if e ≤ 1 then x else
    let y := xp c x t (e/2)
    let z := times c y y
    if e%2 == 0 then z else times c x z

def subX (c : Spec) (x : ℕ) : ℕ :=
  tidy c.d c.n c.p (x + radix c.d * (c.p-1))

def sweep (c : Spec) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | m+1, x, acc =>
    let y := xp c x 20 c.p
    sweep c m y (times c (subX c y) acc)

variable {K : Type} [Field K] {p : ℕ}
variable {c : Spec} {A : ℕ[X]}
variable {φ : (ZMod c.p)[X] →+* K}

def Rep {c : Spec} (φ : (ZMod c.p)[X] →+* K) (z : ℕ) (v : K) : Prop :=
  ∃ f : ℕ[X], Small c.n (2*c.p) f ∧ z = f.eval (radix c.d) ∧ φ (red c.p f) = v

variable {x y a : ℕ} {u v w : K}

theorem rep_mul (hc : Good c A) (hφ : φ (red c.p A) = 0)
    (hx : Rep (c := c) φ x u) (hy : Rep (c := c) φ y v) :
    Rep (c := c) φ (times c x y) (u*v) := by
  obtain ⟨f,hf,rfl,hu⟩ := hx
  obtain ⟨g,hg,rfl,hv⟩ := hy
  obtain ⟨r,q,hr,he,hm⟩ := hc.mul_ok hf hg
  exact ⟨r,hr,he,by rw [hm,map_add,map_mul,map_mul,hφ,hu,hv,mul_zero,add_zero]⟩

theorem rep_pow (hc : Good c A) (hφ : φ (red c.p A) = 0)
    (hx : Rep (c := c) φ x u) {e t : ℕ} (he : 0 < e) (ht : e < 2^t) :
    Rep (c := c) φ (xp c x t e) (u^e) := by
  induction t generalizing e with
  | zero => simp at ht; omega
  | succ t ih =>
    rw [xp]
    split
    · have : e=1 := by omega
      rwa [this,pow_one]
    · rw [pow_succ] at ht
      have h := ih (e := e/2) (by omega) (by omega)
      have hs := rep_mul hc hφ h h
      split
      · rename_i hev
        simp at hev
        rw [← pow_add] at hs
        rwa [show e / 2 + e / 2 = e by omega] at hs
      · rename_i hodd
        simp at hodd
        have hh := rep_mul hc hφ hx hs
        rw [← pow_add, ← pow_succ', show e/2+e/2+1=e by omega] at hh
        exact hh

theorem repX (hc : Good c A) :
    Rep (c := c) φ (radix c.d) (φ X) := by
  refine ⟨X,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_X, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_X]
    split <;> omega

theorem rep_one (hc : Good c A) : Rep (c := c) φ 1 1 := by
  refine ⟨1,⟨?_,?_⟩,by simp,by simp [red]⟩
  · intro i hi
    have := hc.hn
    rw [coeff_one, if_neg (by omega)]
  · intro i
    have := hc.hp.pos
    rw [coeff_one]
    split <;> omega

set_option maxHeartbeats 1500000 in
theorem rep_subX (hc : Good c A) (hr : 2*c.p + c.p < half c.d)
    (hx : Rep (c := c) φ x u) : Rep (c := c) φ (subX c x) (u-φ X) := by
  obtain ⟨f,hf,rfl,hu⟩ := hx
  let g : ℕ[X] := X * C (c.p-1)
  have hg : Small c.n c.p g := by
    constructor
    · intro i hi
      have := hc.hn
      simp [g,coeff_X,show 1 ≠ i by omega]
    · intro i
      simp [g,coeff_X]
      split <;> simp
  have hfg : Small c.n (2*c.p+c.p) (f+g) :=
    (hf.add hg).mono (max_self _).le le_rfl
  obtain ⟨r,hr',he,hm⟩ := tidy_ok hc.hp.pos hc.fit hr hfg
  refine ⟨r,hr',?_,?_⟩
  · simpa only [subX, g, eval_add, eval_mul, eval_C, eval_X] using he
  · have hn : ((c.p-1:ℕ) : ZMod c.p) = -1 := by
      rw [Nat.cast_sub hc.hp.pos];simp
    have hneg : red c.p g = -X := by
      simp only [red,g,Polynomial.map_mul,map_C,map_X]
      change X * C ((c.p-1:ℕ) : ZMod c.p) = _
      rw [hn]
      simp
    have ha : red c.p (f+g) = red c.p f + red c.p g := by simp [red]
    rw [hm,ha,hneg,map_add,map_neg,hu,sub_eq_add_neg]

theorem sweep_ok (hc : Good c A) (hφ : φ (red c.p A) = 0)
    (hr : 2*c.p+c.p < half c.d) (ht : c.p < 2^20)
    (m : ℕ) (hx : Rep (c := c) φ x u) (ha : Rep (c := c) φ a v) :
    ∃ r : K, Rep (c := c) φ (sweep c m x a) r ∧
      (r ≠ 0 → v ≠ 0 ∧ ∀ i : ℕ, 0 < i → i ≤ m → u^(c.p^i) ≠ φ X) := by
  induction m generalizing x u a v with
  | zero =>
    exact ⟨v,ha,fun h => ⟨h,fun i hi hle => by omega⟩⟩
  | succ m ih =>
    have hy := rep_pow hc hφ hx hc.hp.pos ht
    have hprod := rep_mul hc hφ (rep_subX hc hr hy) ha
    obtain ⟨r,hrep,he⟩ := ih hy hprod
    refine ⟨r,hrep,fun hne => ?_⟩
    obtain ⟨hm,hq⟩ := he hne
    refine ⟨right_ne_zero_of_mul hm, ?_⟩
    rintro (_|i) hi hle
    · omega
    by_cases hi' : i=0
    · rw [hi',pow_one]
      exact sub_ne_zero.mp (left_ne_zero_of_mul hm)
    rw [pow_succ',pow_mul]
    exact hq i (by omega) (by omega)

end CubeOakleyMo383495

open Polynomial
namespace CubeOakleyMo383495

/-- Decode digits in base p and space them out for multiplication. -/
def unpack (p b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, z => z%p + b * unpack p b m (z/p)

theorem unpack_ok {p : ℕ} (hp : 0 < p) (b m z : ℕ) :
    ∃ f : ℕ[X], Small m p f ∧ unpack p b m z = f.eval b := by
  induction m generalizing z with
  | zero => exact ⟨0,⟨by simp,by simp⟩,by simp [unpack]⟩
  | succ m ih =>
    obtain ⟨f,hf,he⟩ := ih (z/p)
    refine ⟨X*f + C (z%p),⟨?_,?_⟩,?_⟩
    · rintro (_|i) hi
      · omega
      · simp [hf.zero i (by omega)]
    · rintro (_|i)
      · simp only [coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero]
        exact (Nat.mod_lt _ hp).le
      · simpa using hf.bd i
    · simp [unpack, he, add_comm]

def allNat (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => f m && allNat f m

theorem allNat_ok {f : ℕ → Bool} {m : ℕ} (h : allNat f m = true) :
    ∀ i < m, f i = true := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [allNat,Bool.and_eq_true] at h
    intro i hi
    by_cases he : i=m
    · exact he.symm ▸ h.1
    · exact ih h.2 _ (by omega)

def oneTest (c : Spec) (z : ℕ) : Bool :=
  allNat (fun i => dig (radix c.d) z i % c.p == (if i=0 then 1 else 0)) c.n

variable {c : Spec} {A f : ℕ[X]}

set_option maxHeartbeats 1500000 in
theorem oneTest_ok (hc : Good c A) {z : ℕ} (hf : Small c.n (2*c.p) f)
    (he : z = f.eval (radix c.d)) (ht : oneTest c z = true) : red c.p f = 1 := by
  have hn := hc.hn
  ext i
  rw [red_coeff,coeff_one]
  by_cases hi : i < c.n
  · have h := allNat_ok ht i hi
    change (dig (radix c.d) z i % c.p == (if i=0 then 1 else 0)) = true at h
    rw [beq_iff_eq,he,hf.dig_eq hc.roomXY] at h
    rw [← ZMod.natCast_mod (f.coeff i) c.p,h]
    split <;> simp_all
  · rw [hf.zero i (by omega), Nat.cast_zero, if_neg (by omega)]

def endTest (c : Spec) (w : ℕ) : Bool :=
  oneTest c (sweep c (c.n/2) (radix c.d) (unpack c.p (radix c.d) c.n w))

theorem forbid (hc : Good c A) (hr : 2*c.p+c.p < half c.d)
    (ht : c.p < 2^20) {w : ℕ} (he : endTest c w = true)
    {K : Type} [Field K] (φ : (ZMod c.p)[X] →+* K) (hφ : φ (red c.p A) = 0) :
    ∀ i : ℕ, 0 < i → i ≤ c.n/2 → (φ X)^(c.p^i) ≠ φ X := by
  obtain ⟨f,hf,hv⟩ := unpack_ok hc.hp.pos (radix c.d) c.n w
  have hs : Rep (c := c) φ (unpack c.p (radix c.d) c.n w) (φ (red c.p f)) :=
    ⟨f,hf.mono le_rfl (by omega),hv,rfl⟩
  obtain ⟨r,⟨g,hg,hj,hd⟩,hr'⟩ := sweep_ok hc hφ hr ht (c.n/2) (repX hc) hs
  have ho := oneTest_ok hc hg hj he
  rw [ho,map_one] at hd
  exact (hr' (hd ▸ one_ne_zero)).2

end CubeOakleyMo383495

open Polynomial
namespace CubeOakleyMo383495

theorem root_period {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]}
    (hg : Irreducible g) :
    AdjoinRoot.mk g X ^ (p ^ g.natDegree) = AdjoinRoot.mk g X := by
  have : Fact (Irreducible g) := ⟨hg⟩
  let e := (AdjoinRoot.powerBasis hg.ne_zero).basis.equivFun.toEquiv
  let := Fintype.ofEquiv _ e.symm
  have hc : Fintype.card (AdjoinRoot g) = p ^ g.natDegree := by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      AdjoinRoot.powerBasis_dim]
  rw [← hc]
  exact FiniteField.pow_card _

variable {c : Spec} {A : ℕ[X]}
set_option maxHeartbeats 1500000 in
theorem prove_irreducible (hc : Good c A) (hr : 2*c.p+c.p < half c.d)
    (ht : c.p < 2^20) {w : ℕ} (he : endTest c w = true)
    (F : (ZMod c.p)[X]) (hF : red c.p A = -F) (hd : F.natDegree = c.n) :
    Irreducible F := by
  have : Fact c.p.Prime := ⟨hc.hp⟩
  have hn := hc.hn
  have hz : F ≠ 0 := by
    intro h
    rw [h,natDegree_zero] at hd
    omega
  have hs : ∀ g : (ZMod c.p)[X], g ∣ F → g.natDegree ≤ c.n/2 → IsUnit g := by
    intro g hg hl
    by_contra hu
    obtain ⟨h,_,hi,hg'⟩ := exists_monic_irreducible_factor g hu
    have hh := dvd_trans hg' hg
    have ha : Fact (Irreducible h) := ⟨hi⟩
    have he' : AdjoinRoot.mk h (red c.p A) = 0 := by
      rw [hF,map_neg,AdjoinRoot.mk_eq_zero.mpr hh,neg_zero]
    exact forbid hc hr ht he (AdjoinRoot.mk h) he' _ hi.natDegree_pos
      ((natDegree_le_of_dvd hg' (ne_zero_of_dvd_ne_zero hz hg)).trans hl) (root_period hi)
  refine ⟨not_isUnit_of_natDegree_pos F (by omega), ?_⟩
  intro g h heq
  have hd1 := ne_zero_of_dvd_ne_zero hz (show g ∣ F from ⟨h,heq⟩)
  have hd2 := ne_zero_of_dvd_ne_zero hz (show h ∣ F from ⟨g,by rw [heq,mul_comm]⟩)
  rw [heq,natDegree_mul hd1 hd2] at hd
  by_cases hsmall : g.natDegree ≤ c.n / 2
  · exact Or.inl (hs g ⟨h,heq⟩ hsmall)
  · exact Or.inr (hs h ⟨g,by rw [heq,mul_comm]⟩ (by omega))

/-- The checker uses one prime and two packed coefficient lists. -/
def verify (c : Spec) (w : ℕ) : Prop :=
  1<c.n ∧ c.p.Prime ∧ c.p<2^20 ∧ tbound c.n c.p < half c.d ∧
  half c.d / c.p ≤ lane c.d ∧
  2*c.p < radix c.d ∧ 2*c.p+c.p < half c.d ∧ endTest c w = true
def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p) && allNat (fun i => p % (i+2) != 0) (Nat.sqrt p - 1)

theorem primeTest_iff (p : ℕ) : p.Prime ↔ primeTest p = true := by
  rw [Nat.prime_def_le_sqrt,primeTest,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    suffices hu : ∀ n ≤ Nat.sqrt p - 1, allNat (fun i => p%(i+2) != 0) n = true from
      hu _ le_rfl
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [allNat,Bool.and_eq_true,bne_iff_ne]
      exact ⟨fun h0 => h (n+2) (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h0),
        ih (by omega)⟩
  · intro h i hi hi' hdiv
    have ht := allNat_ok h (i-2) (by omega)
    simp [Nat.sub_add_cancel hi, Nat.mod_eq_zero_of_dvd hdiv] at ht

instance (c : Spec) (w : ℕ) : Decidable (verify c w) := by
  letI : Decidable c.p.Prime := decidable_of_iff' _ (primeTest_iff c.p)
  unfold verify
  infer_instance

end CubeOakleyMo383495

namespace CubeOakleyMo383495
open Polynomial

noncomputable def minusPoly (n p : ℕ) : ℕ[X] :=
  C (p-1) * X^n + X + 1

theorem minus_red (n p : ℕ) (hp : 1<p) :
    red p (minusPoly n p) = -(X ^ n - X - 1 : (ZMod p)[X]) := by
  simp [minusPoly,red,Nat.cast_sub hp.le]
  ring

def trinom (n p d : ℕ) : Spec := ⟨n,p,d⟩

def testTri (n p d w : ℕ) : Prop :=
  verify (trinom n p d) w ∧ 2 * p < n * (n + 3)

instance (n p d w : ℕ) : Decidable (testTri n p d w) := by
  unfold testTri
  infer_instance

def PrimeWitness (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

theorem testTri_ok (n p d w : ℕ) (hv : testTri n p d w) : PrimeWitness n := by
  obtain ⟨⟨hn,hp,ht,hr,hw,hh,hu,he⟩,hl⟩ := hv
  have hp' : p.Prime := hp
  have h₁ : 1 < n := hn
  have : Fact p.Prime := ⟨hp'⟩
  have hc : Good (trinom n p d) (minusPoly n p) :=
    ⟨hn,hp,hr,hw,hh,minus_red n p hp'.one_lt⟩
  refine ⟨p,hp',hl,prove_irreducible hc hu ht he _ hc.tri ?_⟩
  have hd : (X^n-X : (ZMod p)[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using h₁),natDegree_X_pow]
  change (X^n-X-1 : (ZMod p)[X]).natDegree = n
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hd]; omega)]
  exact hd


def CaseOK (n : ℕ) : Prop := ¬ IsPrimePow n → PrimeWitness n

theorem ofWitness {n : ℕ} (h : PrimeWitness n) : CaseOK n := fun _ => h

theorem ofPower (n p k : ℕ) (h : primeTest p = true ∧ 0 < k ∧ p ^ k = n) : CaseOK n :=
  fun hn => absurd ((isPrimePow_nat_iff n).mpr ⟨p, k, (primeTest_iff p).mpr h.1, h.2⟩) hn

def SpanOK (l h : ℕ) : Prop := ∀ j : ℕ, l ≤ j → j ≤ h → CaseOK j

theorem singleOK (l : ℕ) (h : CaseOK l) : SpanOK l l := by
  intro j h1 h2
  exact (le_antisymm h1 h2) ▸ h

theorem joinOK {l m h : ℕ} (h1 : SpanOK l m) (h2 : SpanOK (m+1) h) : SpanOK l h := by
  intro j hl hh
  by_cases hjm : j ≤ m
  · exact h1 _ hl hjm
  · exact h2 _ (by omega) hh

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert301 : PLift (PrimeWitness 301) :=
  ⟨testTri_ok 301 4973 38 0xd21558b345f2bc7cf9f1188440511739f85398ab2581da48c0312524c698bba9741d1704272701c912d654a5c377142fad984543f503544ca3f215695dc09f7344d58251bc5714a5a8b5618e816fd346e42a967d69b8853e90bea12cda0b2997ffae3203a88497cb76053a4f054e036e762207f6c2268109abee5b38a1b86f222d3681463e76856571146755338c90e3372361f691e4ff23e4544d44a00c2d88c02d6187b2217c5642fa92aaf6c413f740008acacc02a87bb00956e3fdfcd228a4f68386b0652d2ae5c2526a98d1b5bbc12eea778c7c49c79c166042a35b96279353517ab22231c8710893da8389f2555520f51ce782cf2266a8045c14bd2a69aab9e6af7092ced3740fcbb1ee50cbe07e12c6794e993a334f2d98683a67c51996131e9f15e2a793e46d19dd9d5a8797b17b833ff00c97cb2d11e56522ecc378d426eaaeec9c8eea15a3f7dd482a02e94d2e62d2f0522878a8940940f76befcd24fd1b949fca4e57dd73ae6d4da22c85e831b5eda2a01f61ea0d4f4d37ab81a063e4601b96faf44c0c0b4b3b25c54a2c095c4b172ea38a04318cfd97a358e81ca2fc6c04d04f0f67a751dbab4b24e69687a21b13cdfb65cdc2cac12bddb65dfbd98ce9f05e5105ad4ef5ec632a04 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert302 : PLift (PrimeWitness 302) :=
  ⟨testTri_ok 302 1499 34 0x3f4cadcbad70486093c79e099c623bd137e0321c3c678e10a5355367d5dedf660777d03e87924dfd70c4f395efdec3802a7935a6b4436dbefd4077f76e33be8fe6e9efcd800629b600145073c58f88486220148aa9ac2b31d2efa435837182e57fc4cf6f6170cc9e0a7d34a2c6c91d9c093f807133c9ff6124e4ec89d2a16f471f48777cedca2c57e4e658ba98490865c09a7e0c272ce0e09f33afd1711f707a5eb4b23c0344954ba467e8c780e2df452867dd0fa4b4c85800c57bc56718b348c4e5206e029fb9cedea10ef3f9ea672a9550d37989120ae1288cec97821e82c41194f6aa18322d8805bb13c9872e1e9b976d9a6fa21b2985f97b16b58cdc476a8aa7d8253e7720014dfae0d7e094d989b9e1b2e1cf90dc87f567e732d179d75288fe083ee554100fd7aa0159f5877b5c66a073f6cc1f6cbd35db2ac13a0909a5771adfac7b31dac3a7d70c559dca63523ee76e027147cc83ec2bb9f8df517b711f31af50c5f9826b89e62789458480e349aacbed4d13cf920af36c22dc260d6c4f1e7dd956a0eb8ac306f1a0337b8 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert303 : PLift (PrimeWitness 303) :=
  ⟨testTri_ok 303 2 15 0x142c2c8a73ef37a0e63c02a86a1f5855668a094f15abaadaa794427b1d9a3295e9bff65a0c50 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert304 : PLift (PrimeWitness 304) :=
  ⟨testTri_ok 304 17 22 0x3fad1d60b4bc64b828f2021edf31ec98d91b3a25614156190b7329a796d14fe8412e0e7b9bc3da48efc5e45405720248bfd45cfe859beb8961d3811fc651ad982f7f90cb4307c8dc45254f8606b310207114dbb1d1fa2fbf7a5cb5f94a7c0254180f23a1351a9f37cfc00ab297f080f04451dd1dd0f318b5ed1f66eaf197548361215b5cfb1bea26d80a60b26b7ea35e5648a5468eec18cd069efb8 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert305 : PLift (PrimeWitness 305) :=
  ⟨testTri_ok 305 1129 34 0x130a908f185264caf5a2a14cb651daaa058a5b181731fb126980be163d5dc9b6d0a6596a98578e9f3c924ab8f6639e0ae1ec7aa52ddcc6de51110abb012e3011c60ec744627f576d78ebb90a45657d90817887762a780779d73ae1e0fe58d6cbfbc6b4bdd9871c28c4be7215720688c0fc2ac1a0215a3d899e0f51426311caae3c85e2309bce7fbf6d4217380582da5a3d418fcd99eb25fd8811cb141115172c4d51995b5c74facaf0c3a7155ed1a936862c93c4b1a360f974217a3ade86ca95437be3887d65c09497cbd074d780f29f1c01325a164258f782ec12317832a9074d6bdc6ad3a70788b2ba996ccc3e2177972725d11d5b6011144bdf54ac64631c3b7a6854a5fcd0bdd4dcf5217ded565a35ac0934235fa6a5141a16f8d9658bb8779095930274bf83c491f261561316e18f9ea820595066db62970cd953765096a687d01030cd43dae3d33cd3ce77ca742d906c4306ad0a8241c62b3e2f5ee9ea068a0600c133031c9c3d0e01ec59a2c1fc7e238a9cd625e562c017c448a8a1ccbf162b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert306 : PLift (PrimeWitness 306) :=
  ⟨testTri_ok 306 1571 35 0x18d935934e7acabe7b605aeae8e326b38d9b1aa9f99d3f402b16b701ca76fab4544ec3dc096efc4da2ca4e9a787c2b865ae58241c535c55924bb36418121f8dcd6bf53d574090156d841901ac5b733c89dee83a3f1f0f9e4fc9a1dd403e0d3883880ddb66c230673b8b493926e6196102a3e44d229f93141c4fd4af233ccdf9d22f0e0f3dc833afe20e517a1b0f5de827e319902b1ae2e6993d238772c9d3411362801826a55f723efc17309ebebd202b7520e7ace92d2898b8306ab51b44c4bcb2316bfbc80f9f2a05f2bd91459621818f006aede78de82d2e17d3b5eb81cdc4060e5b809a894602ff5d42276c5f570fd9bbb3796136209a6d03249fc10378fc8165e43afecb681b1731459adf8722aee9dc156defb68ed5aee9436f7ee916089ce5ac687733db8236f667f2c80dc83d2a34e59cebe7a89e3f205e0cdcf8dd05f573bf24dff0ecdd057cca25fbf89b7467e779427046ad0a2f8c40db88b31430904a44df0704a716988d4b69e22029276a4a1ca238a3c201f29837de6cfa072b0fe24165b5432195e0daae4e6df8f2fc5bf78f173921 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert308 : PLift (PrimeWitness 308) :=
  ⟨testTri_ok 308 467 31 0x874050aa7918add39c02a351a661b1f41520334dece7433cd866d3a856856ef44d14215717b144227a8709f536ccb49bf1843c3d76e9c2d557d2ccad24532b904e86666c920c893ba31c95886d5d4c4459f974f874dcec673517c0eb614d6bb80d36b72458a1fc8b156b9192ddc43726274685a160f81982342a52ff7e28966f291ca45f3bcb9fc9d54e379fb63aec3488f05919468bced01a2160737c12580deba47206fb8269aa1cf2dcdf51dd36c226db4de830695515173ce93953cd672259ec8a18e15ea402d52a6a74273714fc7ecfd149ba8bfbb18aa397929fa0ae0b6a5370b0f6e886923a226118933b39b008e0abd3170ecae2770e39a234efb2d459a79d5897138a63d98a31188b99e25c8b0abe2a54fb5c6fad6c32867569cef16fa5fe7bbcad061f402e4d15da438ccb87c08aa71786bf72629037f6daf2c7a37d0ef29c5bda1e6a71fbc313a868830924dd2b98781 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert309 : PLift (PrimeWitness 309) :=
  ⟨testTri_ok 309 1031 33 0x77369533c0d9e41b849ef4abc46ba4dbc72cd959ba554cca0fb6b66f88b0ab996ae62c025b59e92d1361cb51015546050a8df5557dbd52f7d51f930396ebf068932a809d8f2447dfddc0f0694c1f2f15e0b1996a3c7daf7bb556a102678472c06aa7c34a21cbabd8aca31cf44f10619f07a2c494e5c8f26307aa9b02b686fe44a80b8bdd492dcc42015468598788ad6c1d8ee49a60ddef541a60d8c68fc6517cd6aadd44d95462428e4ccc8c05b8ffb2f267a7538d9e6e52f59dc11c0037393fa88fe3bd9e7c6e0531660ed81f2654cc931a903eaf1c61dea17863b7187f95051a959dfc1c6b30a5edaa9c952323349445b5ea986ce88a744455197f4838fbc26f70c06cffe1538fc816a546df4431b330f314e2ef2eddd1298bcb7a92035a7d85225f951ed2022b558981ef7bb1723b5481479808ae1c68239386b9a8d8f70cb05370ecebd6949516e49f7aac882b8558c9e05685ceb8e2ac693a1c205bec7e359601dbf449e3536f5aa72fe5c675d34caf2704ce4f05c7fb6b5054f717962d15dda (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert310 : PLift (PrimeWitness 310) :=
  ⟨testTri_ok 310 3361 37 0x82443017a2a78031ce60814457181c1c5c3747d05e667ce2354b3685a6a7b2089362bca8acf0f9e208f77b51173622772c90d880ee24b3d83d7ef1f6510887732ec2a4c1be3c7a480e4b813b19253ec5f61ff12ce426700be967f660d2af527e4d392b6237aeb3e6ccffae6d7733578084fd70f14f931c7af2728abec74c9d919d7dac13b6b65668ec5a481f982e32410be81e06e25c2d95bccae23599a29212e4c5949f5d17969e8fbe32e1ae57b0596ea053e4f004f5d9ebb166e00ffb61d120a78e4f4d95aa09314a98a6b08530fe22dde25a8598a2376e8611dc82a6cc74efae4d4e96be8488be5a011bb6f404a4a26bf5841bad2c2b595288db404b7ca49a4ad871327cbf8e8d7d13f27c815dc9a2c5a0fb3092d9120db3a964f97b2dec126714044e08de6e0114103f2b7a1a9ccf2d4c211030cb93c6322213aac9dc8c0b894eecb110060fe2daf1af9a20568bef93e03af7db17f573cd7838c70931da9fda3d0a75b368eb71f32e49f84518154cd498bc5b0ba0fa6bca5f6fd3d83ab9f89d30d5f2a8b2c95ff787f20bfd5956ef738785a0a5be231ecdbc24d16a879d5787dd5d7edf2b5ae5a73ddebd7e2dccab30a0bb6ac7121e6545825f0facf6e6ffb7dbed8da8 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert312 : PLift (PrimeWitness 312) :=
  ⟨testTri_ok 312 4159 37 0x18841dbbc70cbe738ce48df5fae5f65bb6b1e7cd8027866f8e9c235b0801721e61536ce25c1fa8717e488cf45bf29acfaca795207be2cc245a64b7093ede4fa30033d48bdb32639767bde07d4e60cf50348b6252f9e094dfe282da1188adfd24d4e538c59f11f1bfebc85ee3452ac7bc0675ce9d1536249b36158f9efcea0eb780cfbf6a2b8b675d02785c12128ff1003f7940270d0218ad419123708d2e8f06e3b63c3e3f117a733c57f5583a539c8b155f8b3c485aef336cb3f5bb2921b7fbfb101d0a523da783f305745d1e29455f0543d2b46d571ef33d8fb2dd300af1f571d9ecd8931073884e2e79fc93fd3e018d5cafcbcb1310a0174da77e41409739567a1aff460e83551dabeec047e506037a0de3588c09ab97ed4fcc4f93b751cd980cd99095660d423ac66165fd6c4ef2bc004a8dd42e33506fdc3c1153572ebf69bde9082ed3908f3047363eff3424b8dc4a1de93d37e8334109f991e82e5dc6679663f997b1fc78ff7fe95ee65b68c363d00b1e9f12430f07e253d699a222acc7c3627381d41a39be8e79835b775a51f06f6cbcbd9e0038769d94ea0256e856c09b1907c95ddb590d24bb6ab81a4288b9fee0e1cf410dcdb31d49025dd0e0674a32f114c17df0f171e5c7ce25d53e6daebf05db72 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert314 : PLift (PrimeWitness 314) :=
  ⟨testTri_ok 314 6733 39 0x22b7173026a58b35b9488eae658b1b6d58d984a00a690f2608d039118c05f22986c44a8e8f7de67cde8787ff6677fbc79823b3e581448c59b4d01098f93946d7521cef7a9a6e7400a5fe11cec341c93b6fb4e01aabd6d0f70f853aea3ac7cb645b597689b159f93213204d6ccb9d1b07a50d3f991987030d487945c2c108e9da366bf98d555676113b20aa2b70803a075c86ec4b0e2548a91f7d911f05d5ddacfcf100cd41108b4522521c4d7ebbdf482c21f39b18c52aa9d397e76b5c634a16dcbda4e1b00377ddee54da0b84c38c4739c9094b296fda39f86299663feb251e7694a7d9fda14ae732e43efc4d73507ca3d9dc6fb98ec4eee5142b174b3fb27da86d1a3d5d934330230664f87e888561d33e12435df2cc0f6f414b21d50607c18c05625ed09f09b8efb72a1572984fc29edbe17c4adf8488825363306fca20c1c224e1918cc75b30a2d061c6592ceda2fe1f26aba67dfcd1e5929f9b9fcae59d4a01054f2a4fe5e412670640ce978f86c75881c7f57ff1cb8d9cf10ce1c48b0f99c99c7c0e1428a9786c0bf99f9d733186714fbaba1c48700720adc10f5922799c13cf24870f301a6d5a0d8b03acf4704418ee82127d7a7b95b0b971007e6b8ac940283f6a1b08fa8a6e6412d1e1761a56aceab0f7df005d37d5264d02beacfc68a3199ce84f9d69ca00b866bb07fd2ef4bebae (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert315 : PLift (PrimeWitness 315) :=
  ⟨testTri_ok 315 1723 35 0x2c335b1ebd1466e9f5da5aae38429e2fc9758d5cb8f0a5055b07d65663a6e506f839d8d419718eb04466d7ea4f4c5774c1a165113b37780a5e231b8976601cf966e9e96dedfa9e044be694477831d8a7da40ee70ef8bf73d77b5b9ed4dfaa0d33bd045ece149056234fd0c02d6a63eb2a7cbeda0faee41209b38cedcbb2f10d7d276ae5d0f3d75a47b661097191036ad98cd0bfcba9dc7d6f2a71198d4fb856d8a99d7438c2256830b3d2a9fb51e30f3b74925ca22a1adb20f0a8906c1f3feb989f80add8796cef0e283b9b3630d457f6de0b7c7682a7d0843526f20b9c87559b5b7d343300fc1a0b131612da1a5ba86ec589b9b7d8be1da7fc85d1b0f4a7a31330d1f26b6579dd4773671c208c9af5d14b9fdaef78a634d02e7fd1a5f30bd91f65d12fb1085efcc25ad72bd6e05fad8feab18419eead2e8e8c2f96bbcb53f0d542f919c818b944e0865200cc5b590f0a86ad7cd004eed7c5a5c8ea8b45ac67dac01ea2723606008538e99f6041d1adc1c4a6ebcfede823aa76659495d9b1677e826e5a6c29c4ccc70b74032cd40eeca334796dc533cffdcea5d760caaaa055c3d65d7c07cdc02e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert316 : PLift (PrimeWitness 316) :=
  ⟨testTri_ok 316 727 32 0x48184446f051247c66e17178c8c982e262dbb2d0abb22cac08aae11f4f0be218425fd364b143a3fe2f6cb151c3c269f58be27996d12b0fafa44bf402d7d438c79a1002577963ff5ab3edc4ff93d1f4f498ab20e3646b7f0120e49c39925aef1e23f9fcffe21de0aa26d677fdfeea1fe12fb3e087f8cbd0ba0d34f71c6eb88f901e288799cb144174c49600f9b6bc2834bbe3456b19cdaaa1f4488f84907e47a8b7d6d23421077bb39512a9e913d88931186dbc699d0f0ae6dcae2344210b90a6a9b60718bf52753b005690e291c28e5042c3d3b7bd771cca30ff4305f8d96cd671d643ccfdb1161febf7efce4ee65a3b95a3be70ff6bae5036e2cdd4233901f0810604087dada2029178125f8d1e86b39e98f710c64e9980ed20816a92f16ca854aa8b5ea049289a5bda136a1a8fe879813c2e244207e18fc438e324c33d53dce1a0f3fbdf32e4563b998124cd75116698842e89b9ae38adeec0f89ff9a8bbf32e3c65063439427b623d756665671bfb1bc257fac0898fb (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert318 : PLift (PrimeWitness 318) :=
  ⟨testTri_ok 318 569 32 0xa750043dadd06461909e16cc8a7b1066176fb231d0e0d3dbc7bb04cfcfa1cc20ca176fa65f83630c9386f4fd54f187eb391cc3969103eb6acdc9dca62c73835a6e5955c7ead5dc212b337c9ec9ade01f1df8f6be60f24b28c415a35b4887035c491a2d87a3260deba6c9ae4764f60a89e22d1fce28cf213ae7eac23a6fd2e41edd61bdf2b93b207c5ea452a94494e56761958cc39bfc273c862fe8ac243acdc93260ab84aaf83e11036b183056ef344a708ba9cc8ed8f5d35d4e273f29a142960077836822db972f1e6d5964a0190a769662a4b016c659c0ca7ca8ddb57d1556cba6298a61cf5099967886169b2ef8dd781c65d6da0b3d07044b3cdda6744dff1c248232634134f834a5f0e7c06d47d155a5aabb9cb9961f5e1754e6e6d96378b0fcf48de7ba8a256f99c76294889ed5be0951cfac07c06ebaf0922cfc034d5ac01f1f22e75407c5e0027adfcbd7a89eaa47eeea5db0b2a4e342dcff99f5dece9b45ef8d6cbc2e6e9a4c212 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert319 : PLift (PrimeWitness 319) :=
  ⟨testTri_ok 319 461 31 0x10a4e41aa36601ca9dcb74ad4890b72917be5aa8edf200d12efe3281d217872fce08e2e7891f19c5e0b9a01dc7e0564804e412bd3d7feab34620d21de3e9ed9f912b51d0c133bf356dd62d10dbafc8d32419d81b5d69a7f4805177bb712d5f0c5406d57adb33fef4f732e7dbf31bbb1e683dd5fc3e94b6af8f9147980fba2f99f16387681c2c9178851003615befe8dd661e805e3f0ac41dbaf12c6d420d4edf6672b5bd5a22e702306314e4ae8570a7a90720f5b6c3de57d21fd11cee5854fdd14571157b5783a714b6ed3b7d20921491f6673a01318d8adc40a8a12ddf2cd5affe3c3d9834b14b80ae91777e793fceb5fb8aeba66895ae55d7fa3169cc46e28d4c84423c124e2084b54e4b2cba113504cf4c85832df80b96bd2e0df165f21dc459d6ab90cf252188ddd4e0f440b45f44c2e620945af42aa0f9343eb605119e73f12561695d7c615de264f089eafaba93d5bbec893b53e835bef7b171804667de (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert320 : PLift (PrimeWitness 320) :=
  ⟨testTri_ok 320 3793 37 0x3d9d6d629e69527311f218c8e33b02d1cfe1376bec30c449c22a8abb4284c6c869ef2eedea50dae269904e7754aa39291493afdfdd0270db0401586252b69abe23c35f13cd6d06563bb6b98e59aedbc13c8d9852c6984589e91c4672dae8dc88ffa9e39c83226a86e9e012ca3c5871482d5f788fb41ba7c1b09ee55d024e9e69faf43402e367e3913f4a42daa64bda786ef5309b7692c44fa29902dd28a9c47c7aec62f7e9c2adb5ce99df23a0136189956d4a8d1e5148057ae14e5ea21e143c2b48112adda6074f896c9e89a1d2bc188d72392806cc80fe5d4e71caf36b951eaed80c0457872a0d73268da86c6ad8d166428dfd680fca5a2792bfd23dd0477fb1c52fd1318906ff4f2277d17d292420df43fa2da4fc06af1558a6204b3e69c820d510d13b8a0ee6e512ea7cc04d71b6e26ccc075e76a25655f5b4195c2dbd91c3c36fcebebc77da5e7f335ec0cde38b53dffebf48e9d004be2b152e4fb4febb8656277f534d5be32dc27d3e0394c5b8be05f49ea57daf0eb52960f95ad4c53664cec8c63a12f27a7506f1d1c085830d0099968bec1888b7753fb2260be416fb71a2de8e5bf0dad4fd4b0dd7d0e16c95e7a61890cc951c10e3733c51206ef2c2296965afcd3c2dfc0ad86ccb15a7cc10b2116f927eb6a633e9c6e46 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert321 : PLift (PrimeWitness 321) :=
  ⟨testTri_ok 321 1307 34 0x2656f1c45d36b3bb442be60d28f606d5653ba758294ce350c11eecba438ed3928f00d432adff2ce21b88b1ffea55de9ca59671d8f060f06eb57dbd844d328b5115a9305b3b75b2269ec7a73798dc0438cdac1b28f2fa618340efb46032bf0bff600cc1ab77911dc966341f4a3d4c0a07df4501912256c6399b00a922eacd7b47fb80786b2c5e664bec6c6bdf99db6e6389716806e01007a702c8a7baad4abcbf7e2e8c2a346e58529f49765da01621c64216ce8d66b9a353abb1b48bfb56b1a5fd88b878ab140a4c2134e9742d53bac6c8492058d360f536c717c7beb44b54f822c479a0ddac551df2fd4f8d251d32b5aa5aae1ad8c71d69f4f91634a84f6be9f9cc6ef1d91c9aa92b26403d32919a41104b5f538108397c8452c9a478a3085d122b69b6d99768d275d2af9c02df3c7442ebfc40c5c22c369ebb9e40dd8ecee4881a9e7e38fca2f3c7332899fc4896779a646784b468740e46ef8b03159f2ed3e918756bf103d67c336366d69d75e8f8f306ccd30b3a21654d2c89a44b45e0471ef99b447a2c3b53773d0b969e09c2919cbdb98500013138a77deeed9302257 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert322 : PLift (PrimeWitness 322) :=
  ⟨testTri_ok 322 1693 35 0x1fa760dd1c73e00a3bdfe6e27663a6d686ea82ea54a36b682112f52fc6e588a351869d18edf0230c763641b3efa54b8d4f90c5c5971f9002837e2aec133720d3846fec4b54a509c7342dca2e117020c97e1b24c974aea258349b8cabe76bcd9248054615584e955b896387d867275a4eeb91a759ff86b392d85f8edf342e11848ed950d7fb8437884ccc4110b066a566af7887070f46900981eed4b381fa88494c11c00eb9111476cfca83565f8f311b1062fd623900d51ddff1b1d0f54fe574ad88f3f3eaf178220ac76bd3a923fa2393dd904cb8fb0fa029f4828caee923b889e8131efbc5ecdb29414d43fbb174ed0a6dcc733576a024615873d0604bf1e7f137adb049d3e30abd99016ec3ba172b9f54869e6bb6ddebc1345d0360850d39d201d59880333bfd253627a7b5b087bf9861059d2bf2e4de7d8dc0dd6d152ae6c00cab3309ba0624808947bf31bfacb9e4006de1fcd0bf8848f75860aacaf448bfc0a9fc73d4ecbba4056338e701a447e99e34146bb6b5905edb4762ccbfb2278c7d5c5aba6178598e91d1b70947231a46bc4ce8d9b291898e00f1ff98b80ecf62012a43355f54635a2c29fc814b62b4 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert323 : PLift (PrimeWitness 323) :=
  ⟨testTri_ok 323 2389 36 0x1ae9587dcb5e0aa2b2b1d8e6aff2c89a462dfe9f88490ba253118750c6df2425dd9474b3b91205a7e3c10a5b77042ee43c0b0a813e876f8bb70bdeb80a32cdb9441356c185d01252019094e2cb9298cc148f19c19e34cfb945c65c02f6169d149b88c0076899c86a4858471940224f8f713583c54e0d9f8e1af87d60e0361b38ab9d32cc23ceb6a623d0eb286ed25abcf54d2dc8129f918963dc3e69b457ce1c231574a57054259dfa0b9e509d1bff85d444f1849d2cdc37a63545aabeb21b8bca257678c52eba8ee6ff44dd8fbd95a5d35f48ed8eaebd492a1d13e1208e008c72778383da84910ea058754215ddc4a3c639d3b48c65125ac7dcd140f427f651aa3135dadd10d800da29b2cff88b751459e4dad83c76ea96416f17f43eedd34fd7e7148564de06b7101f936d090b69a7417ae349fe50e0a35ec1ed791eb339f6cd4e6f0b4f0e9068e2b178ec308bedeb6693c2acfaebc772f94b0f75a4f77dec1811796f9ed5d386207577b9dea259a932e8671243c5b2305e163ca0b717e80cc67c51d95bba847d4abbe17ec19f685332d0ec7c1df644e2df2f1188ccd7c231f9013dc41a69d84c09dbd6e98d0c3e904c3a4c3a4e061e9b20e5178510ba0dece333118b2de (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert324 : PLift (PrimeWitness 324) :=
  ⟨testTri_ok 324 827 33 0xc67e30dfc8a974ada4a8b4e0b7df59d43057351c4097a9cf06e7437bda0f1943ccda9bebcd9de31face38a694605eec99e84889ca6513ae827afef24936661d508769387bb9aa063004c63a12c8d6b1320a31b797065d9c663b91fe41e8707129c33ddad44564061393b83224092474fe86a1938f05ab1fe86b3d39757f4ef9889af99fafec3061a3d27f7f0e5b39119b0826fbc4e2ec99e7ec0e5068c6e275f19585126defc1ee058fff7f2e94c009d030d403b88c3ef8504f2c0ed5f423aa9a61b1d98acfb379afba0f5bcf5ef30d8abcc921d94d9958c05adc4f74917734b1c4d9b27985bc55cff02b981af2296cd1cacd7c18acb2d9079b0fcf88eff60db5c99b2dc0ede017e933d23b86f6e89b2a5478f76421a501589d619d96dba87ce4b814f887a493bbceb6ee5492f891e322d4ac1a1a260078972a50add716cad87d497db0b7fde3db4c96444758beca679b2721efa2b83378b598e91a0ae69a939b07fb51fada26cc62238bb4db4570e92f50f880bca8ab9664b6571b8eee763494c5476a3ecb08a28b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert325 : PLift (PrimeWitness 325) :=
  ⟨testTri_ok 325 4483 38 0x31b9d8ac6db9bf691846b92bd3ac605c7be2f7c2b8d862c7821f537ecd749772fdcb627d11ec59006b394fce05f2e22a5edd0ce5e58a3b541e88d223a43543c555fd2d92debb5c50d8188ddb48a126dc93d6971b1b898c52609a5f98f3f72babbee64d3de960dad8cd3e382f6387495cb3a39819b6269c09dab6a785d5f22f569c0f8f7c5264ffc8faff65903e7ad52c7f94528191b56b399f4efcd7aaa5cf8ebfbd3ec8ee11b3aa7a3a5f430cc2e44edce3e089496e1dc94e821a3956469f5455eca49e05811fac06f15f4529dba98bc84e620b44a34e1aa1eec0ee87567173f81d9bca6bfd6ed4e1b3e7916eb5a4b672d19e01f39f300c31a479c012e995cb2ff9aecf6fcbd741908e6c946f3387cee3732017f0c0fb4ecdfc9590822ed685446d09b4047f38b0ea838df11820d34336e7ba2acefb37c88b72da129414a2b00d3402f0ebaa492fd971267b9931565e241eb3b6e822b80c5575fb1497e4fb4bc075d1f1e98ebb96bdab470bf1d547db127b4bfa17bcd3a604497938ba5905ec6376eddbcb919617cca9ed50754db4f72648ea270ba4b1a19a67929afb20073b0744fc90f23c584d63b5c2e752b455998e88a20b44b95a98d9552fb76217283433b93f16ea9244502707794447e8a09d3f9ac0a230c299e9b0af760a2bd17140669c5cfaec31d9e5c4d3411c5b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert326 : PLift (PrimeWitness 326) :=
  ⟨testTri_ok 326 12911 41 0x3d8dbaba8cf78a3f372b8ec98e2aa1fb156b2f12fa85b2cc62f8ac24f32ecc26cdb44a82cd7a47fcd324ee2cc7d9767142cb5225d5084a434522ad852dbf33c660a585f62c304a2e43e8c162c53df31d2c625a0e2f0811bda4717f885349c285a4188616f83089f83a4fa73328a9cdd8f083e1c68ca1ffa06e6edb6228622312e374358836b69bf67c4b328260239da1875ff8319ff580d8241b4c3099ecacfd52d06404aed1f800fd7acbe336f054e0c0f43ed7030f33489f4564ec8254b72510572991e42be0822825963c84acb653203ce551b8dd77b0b13e0dd40e7ade9c563f4b639c76dac1823c787f44b146c5c5b9f3f0708798abd255e17b7303a6624ce94665752e3383e75c35adc79b4c841c062cd2c10be6be96d56ea663daa4c06a3fe755f9761ac7c30f62c994e7a9a5e9fae07704f0181af64afdfea63d79ae6ed780365866ba0de61aed5b4b5b2391945fec3b574a4980f9eeb6e45972aa5c0b13455da998e523d69cfab3e130e28d5b0bd0b6c2170b06d5c79add70ad3477fcb435241f89b6cabe70a42848d85bc94dfdca75339311656191c8e0e7ba3529e02fa7a1ce383d7bc7442c56c6abb3be968f39f3f832a6ac7793ee749a9a55c132524a47ef9112c5a4880dbb579925a3b0b1e669fad4012755915581a11996852f7fc0d2af28eafc02d991e1f51de35ede2623312b48f66876cb6b1d8931c01859c6d76da29434bfe5d37c2d94256248a2f9b2d183aaac564562ae9ba02180cd8340829462d2faef3a7a74b04 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert327 : PLift (PrimeWitness 327) :=
  ⟨testTri_ok 327 2039 35 0x2d30394059667f56d47463193e747cd28fa3607f472e2b96c148b04272c086cbb321ab4e3d3a19e33000d6eb91a0916fbaa462579980f216118cdd899efe741f332927c22b8ce3b903f9d78707907f8da251e6e25f3f39e49e23b150d81a0c14d22c94b5e28ae85b7b0ac683f811cd8f0495bacbbf561c329dc162fecd3915d218ac0a28ed3eab585ddaf84b40345a4e2c281c2e026a997e1b5a38b7c71e12161e72c6acf2de22cee5286b4b736749cdf6a15da5c061b4c2e57c363398b0939c77adc2c60a377a5ab5cfe3a1f988caa443cc7ef1a5d07cccdbed5bdb7ca2ba8e5d4644b7376c371be284b7359aeca76d4eb7687805f0fc48e5d2d40caf88f5cbc208accbf13f4448a64dfb99621d819d733e86d9b8fb43e38e7f6b2e37288627cb35eb3d672a65a56f3d6eff5fe74d81fc52fc44865b8a56c84f5503a085836e1e3f4003d222cdac6cd9b4564f6dd893d92d6cbca865d00427599cba5155b55d432db5d12e05d835837bf6bde27f024941557aed2d82172639e937abbe2ef71054404dc8798ca6a7d49ee7fa3519428ca3b4a0d1dce9947e855d7fe7dd6dd99ca6308814058e2ab8742d66a20f3d59b4654a29d4491e1271db8199d79e06518aec1 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert328 : PLift (PrimeWitness 328) :=
  ⟨testTri_ok 328 7019 39 0x28dd4d1b3681ff305ac176bb513f9720c55ef30b62d34a999531d5ce815a26a9af6a9fdf32e7866a638875302c9907a4f7fcc14044f4dd4183cfe7a8bfb7897fca36eff95753e12644fbf1770d068a363c23cdfd62ff401d54282b482a425b7105613e417219b544f948dfe6d649cb790002fffa5f534840aa07d4675dcff9db1981e7be46ecb29535bf65353fcdbf38d76c1bd97419131af2dfa9de60d9d6dd491d006de05ad13d630853675b96a1e695fd3395518bff35275b723a67a246b4876533c6532dea5af4504d4d734f578f1a27d531e4e56c9ac6b9be28bd32659d688ef481727100fdf78916d0dcb1c9048ac8432d9a4459aeff0d94fb4015b4b44ebbbc8da8b49ab970aefd877803fe6ad0be5e3df92efe3e3a14612a8eb53b76806d876518fc0bdcdb5a20d88eb8cc043ec55e001d081cc83f2a31093f79cbaa92a95cfaf2dfc07a38168fd6b73e09e88737419f51f51e0993dae104a4f9265613d0fc5b711527f203f3b0345be12ca250c1c4c0224b50d51e85384a06d26158e71229794805af46d7c72083b3d0cd19039bf15a2bcf1d9c38c0d57aef374315a47c99b020ba3795575fabb329b78ddd2848fe41a6765cbd975d011559a1ced24a466255a701cd993ad4892537e43f0a4c9f830147a6987a270a48e99132d199d60aaa71455ae729e2f8da72c8a1ffcb81cb3e27184b4ee687226c87ac3b59c5c72ffddc932c24d82b912b08 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert329 : PLift (PrimeWitness 329) :=
  ⟨testTri_ok 329 239 29 0x93714e0e49530e08d6fd19d0305b2a34b12401357b567230e9b6082981ab04e39188faa2535de139e683a6f63ca10295ddbe1e8394dc845a8ecd5e38a8cc4d945467c20376e8b6eb192a5cc75a396044c659e5aee770113c69366a26269055c69b996abd15d414626969ed4b2ff4bf20b3315f88f7450ee1340d506e4be81ea483706bfc9f4edac9f4ff20777fb38f3436f8731e924142e52a65d78feb5791bafec2935861164f4b035fd9d2d67b875c00d69c24e14c017012481ebc90424d4352cbdf308f6b80cafc096d398dd82db269b39f51cdbf6ae9fbc270ca4e9efc75c32b6dac36b2919ecfba1f517f1b36078e2968eb5a4545998c2a95dc8513e04c88882ef52052e77d4083744f93870df903672938f95db2c861e1bfea2c553a38783b1f4c3e1b8bf807750ecfe391d44861e6975174def5bcc3fdbd44724c3b294b4eb89757 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert330 : PLift (PrimeWitness 330) :=
  ⟨testTri_ok 330 257 29 0xb787079cd2d47e2fb0e800e5f42ebd534aeb09ebcf934e5cd3139ea5745ac15cb27e185a88031b513ba2d3af232554b1c25a8e000940619ba63579ff792c4d1cb5b5d36931b6f56712a28d86fb3a99e22e2607a3c51080b217d972de53722253774187d255c744c07d25067e516e6069f7695083def6eb6f2befcc36d8984a7445cb55f69ea085177b34d9e6cae5c7ab100db497dd03e5f97bd60079fd58f43e0771a270e230296136cf35045df821c98c3b1e80e69b0e403ff127ad0555c0ad75e2ea58c62e66ae6d8b10200123bba06163ff6e623740794ce76a83b1edef8950d45c3ef4fe9088f3a84dbdf0130ecf7c9d02eb040747659dc9f86681b94fb59a1af688f68963e0470161b4f8e83325a91a5aba2aa3150d12f2da201246077c9566d8bae04bb4e33173d42847615d24f2046f2eeefe9e6abfe56cc24669090a75d3f818b4da39f0cae7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert332 : PLift (PrimeWitness 332) :=
  ⟨testTri_ok 332 5003 38 0xa9b9a443e22627707d044cfd341c232450c9ccbb828671908699e5d76e045b1c085edb0c223cbec8ed504c9a401ddb9f7ad81d6457a72d01b3dd503b7f35441bde9dba79bcd872e9a33c1439df2696cee53d047c2ab1f5a7daa11cb3824c1a4c53f477dcfed52ba1d19bcf243e4afc69e00b524e4046565a3548148e135f0f715d36f83a0f4b5de8cd47fa2c6b3ca207e612714e28c6c76de04ba7496e68b9d4e27ea4a24ff50925ae86a00c8b31363039dd7e315b92e968fede969f5e37aaca0ba030e0965df0756c26d68e6d0616c86e14acd6645cbe30ef3bd25687000aeda6d4d319edbf716c85ce9fdde4478a5277004e3c8ef40c7f8478cb703954232b4a01284a1b756c2da8d8a87ce74ff55707c6ea08d259c9fd2c65147aa7579dc8fd06d8e34a08b2103555abb0635b2f4e7c40be5a0ec37a0d90ce1ac88a996402c68dcbe44ac058a5b3d60afed3b7361df2df8216b408a0d4641ae475b7ef3d62849bb764c1bdc61e222ec26d2eb2becf53010fd926dc7af43d864b5277abd250f9c77cfd1e9ede1915a26a28abc3b8ebe47afad05b8f9b7767ef8bf15fbe1edf4f5b8fdcb7f1ccdd4d88010f7515949d1afb8d46d8aca6f4ce71b30e4fab3bf83b30aeaa036e4d3c369ac4b1c0a75fbbd4e03bb0d22de81d4379cb6fc3700192cb8c9d99f82b900cae64db4721c81a53231f40a65d5c389af5cddc3c443c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert333 : PLift (PrimeWitness 333) :=
  ⟨testTri_ok 333 5659 38 0x926a073f4507d42d5bed60cef716283af9a055b692d3c81025cf438af1d57c9b17909f45f1f52cdd0de2cd7199579102c8f8e7ccf7c41d757dea1079bfeff8b0682f9b4ef8bbf61f02e00632948da73303ea9310884de531fdccb34fcc9d05223bc18c995d11758476ac48f786fcb69c35263df6f5f53990f06c2ee0b471ebfae6ce95bba56a58938c95a1cc793c58166ec407d1589aab9dc2df16fb96ee0143c36a163afcfbd0b59193b4a7930d13ccb8d3c5a17339b1d850cc8f758ba7f3fb5505c37db0895714fd91ea9a21a28f81eca432b3acd40b076a45b4d9dd157d0ad7519b7709d43d2b2b04bd5c3e8030288c7c31ab73231246f21ddc110d2ca60d365a9970c7c06c0169ec5245a3475189615d79b1148ab467bc9ff6eddc5f768978d683e850068fef23cae3b0b2409aaf72d6961c1892893ba457abb248ba20b2f6f31e2211c9ab2ddf7d409662dbaf43efd8c84cd027e7ce5344a5d6f79f0c85c4795e771cf6cccd23fed2dc85a50054dc28220cf213013fc8a30eaf73be27cd83278478e85395e5863548e917a0f25d98d34ab2084cd3e1660ccb7e827799621116994eb8b6afd6c0654139cf38f3d77a8f4fb6676e22811cc51f375e972a1dbf6dd9c5dd04d33a458e9e89d817e4ed261caee94b5d7f5c40e1f1187a5af7848ea4ce6bc7ea6daf466abc27895389cdfb10debc98c653d5a985654f290f7267549358637a0f52 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert334 : PLift (PrimeWitness 334) :=
  ⟨testTri_ok 334 1847 35 0x629410c09c562fdda3c801d47e56e780e535028f59b6c3375fab1204b6b067eca5bd7c5a5ea58a86c5e77f85bd8431c7e2317fbb385243720f19bf9fb93c600531d094af6423f9eb917988cfb22ef9e828f16a84fb8892c4566f8472482e308d742ebb1e6cba40b6987088c3f60c2b8603106bbde4beb64d2412d90dc24adcbacdc0843be2f038d731c088e497e842ebfbe53b9bad3fb0ad1809846234f863cbd072d2c1e8e043cf23db1811b45a9494885a8d3645711a04399cc02195b45effa26843754f08248909bdaa251d2e9b06fb05fac6d6337cd92bd025f157863c934d07c37290f068b17a9a5c5cd3dc8a7e6a83a64c6939e56a567a0d3a2e09105c969f8c0b39725b065a44ce430fdf08086fd78156c933375fb395290b8881fe21dcecdd9bd5287ee20a2d395b3d80049cf2bfd2a976fd3c0a7c38341f72ec6c2221a015cc12a5f93e21265fe15fada5b9535ff9b4220730aa205b788da5001fd4b3cf6189a0201cff7d057c86c11f9871459332a4b947c726f64428fad47d1c98e558b4332772b6a1acf9be7019a2af71ac3d263ab4fa45837ae435df7125baef5e62666c8a47e3a9d23d537ed58ac708086731ad624a26f196941ab81209589b0174c3a93f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert335 : PLift (PrimeWitness 335) :=
  ⟨testTri_ok 335 1229 34 0x73f2df4723b92a72878a24c6fc98082d79e228c41ca4942c652eeaa5de2162499acbac14675cb101daca56aa7ea67d3eb598a03bf0f89b5a163fc2e3bb616b7175f7823659a2cec9ad9140fddbcba3dbe6af686a6439fcf6854d347e13e99d0bf5df7d7c3e2f190acde75b13b6929bd6042019e467b25f6e97b826343a5349b8203acc5f22f7fcc8dc8f9ca9da9c2ee6360bfee9b5ab1db465023cb18288b6c652a8594f02435af9eb8d69d8a8799012168d564e818ea12f4e7dae04375dba66d2480f81624515562e405a41bd72df1708e0f8506fabb0d2764cf8fc149aca5d4531f90fd86dd56caee8027caefbebe5599ab2f504baef55cf69d09386fd3361f5c0fe8666808a9296572d589837599da81bdba5863e334a2c9fe0a084704450f552bdd1b26b75fbad36e2e6e330ef826c8d59216718445e318e44f7fd9e335acc11db094df39748de2dcb2e73e0ced48b4875798f2e8d9d8ae1b97b98fddb7f7dc4618a0c81c28ec194cd353462f4a1d7516f4a5a5f2cf9a7d775bb07c0165c4725c750abfd53539b41ac07c27bed590c015b50d2cbed758cf83b125557992022eddce09d949eff4d3c1788f53 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert336 : PLift (PrimeWitness 336) :=
  ⟨testTri_ok 336 5273 38 0x2c1bf4553e69728c16b6cb9e0b54a91893bdfea5f402169a5a2c111681c60588cdbae07a6f8e552eecb8338d390bba47303b70685fd28036c7052e21d0d53a41b394c32f87e476c08630975382eb34626bc8e97ead8c6924baa3fb59684c40515ca2d87b86847d17a264df89a92ed59bf2b327e3509d624d2fa962a74655889c244c71e5685e7324edf5adb246745a6b6a39c08b116a893427572f86ee723fea0a69c9f2cd0db6df0842dac184d8bf371561800a31583195cac3dfb108eadc70c8e6ed4490626779690396675149970740885a6a7c5371aebd183c9ec49eabe69f6ea6c96d7e743ea3589c21e0211421c1d6b5c398ce70f03c34d17e418edbf5f78c5f8b8c277e78dec211836b8ea34a66d34c6f49d3276d0949dee43ce53928c211006a9085c61c21c7086ea2875f9476447c0ac3938b3223cdadeab3070e04e343a1e3702478b6d70ce585c31449cce0115cf27a7a1acfc380579beca0242c822e6a81894962aa98ed3627f9497d061dd7eb1971aed7deb4f67a97eeb8b19be18fca8e55795da2d2cfaad8637ede397ece0efcf3dab13b79d36433089e60d4e1d61dbf12c344e14a8df64b4e0878ca3c6728c44e78eef67375950ee3e970e18a67b08ea798cb4fa0cc748011402f7af1ca39307e1bbc8e47ad89e7223f8a41c8b461adaa2225cec96a2bf9b6796fb9501ec3d94a256a65c7b55a11c4ac7ee1b9f82d3bb814b54 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert338 : PLift (PrimeWitness 338) :=
  ⟨testTri_ok 338 673 32 0x43cb9771bbc3d68fbf0488c11bac3dfb08ee61d4effdd851c797bcb21832d5750ff5ab7405c5afe5cef786d1cc424cf611418a8c2e41ab8f534a5cab555ab299fe45f064a1f509667c9cf3558627ca4c82f6f6a4ffa885b81afd354a6fdf55115a22ac533f698bd4c666ec80716943747549f21edfc0ff89056663021c002fcaec95e0d32968ff4fd266ccb294f5e4bca5f9a8adc5e5154377a990fc2fd3480ce50c56fd81a7ea7009a859818621e3c781ad4ea9d86c0f1827ef524d8445bcb6fa9886a61711bcf0887ff1cf32eb27decf778c622ab5b57021d933cb3566ff8251b9023a9792dca5d2777b99f95fa34abf9a5d802201c1f70d745f993b605cd1065194482c8c0c8d6e11c1da233a7689b39a428e3a16584d029cc5b5f1097a53204056edbfbb69094003f38f4caae36312dc0ac10fed1b1c92dc436752ddf700fd18a3d97d47263cb7f19aa467ed5694f93d9d9733ee9db4c9a539e197006bc4a93b040e94dbc0f98a14bdf183011fe8c7b0e09314c2715415c58c6f5dedc33b8805f30ab016db63c06c51e659 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert339 : PLift (PrimeWitness 339) :=
  ⟨testTri_ok 339 13 21 0x210e4e938e4b1ba059f0b5dda53a3e78b5428332cb0c2313e2ef77827a0653e1a94532f80981f9a0825fc23ae74c7afa8dc84bd6e3aa8c6a839c7a3258e0a98b9cd399fa1e3c45ec0e96af5306e63dd2951948b05ba4233c7b3a79fc8dc5485a08a43f524fbd34c37d265996b459de7326e68a8e8cba794329f0e06e74ebc737f8c8e64fda6256c49ebbb7b325f093219d02776cc308057652577bc916 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert340 : PLift (PrimeWitness 340) :=
  ⟨testTri_ok 340 3463 37 0xaea43bc228d4227cc4f6ecd08cecbacf8d3e5fda2c01d7f8426dd4e85f780e9464fca63b4af008b987e45c0265e68daa02735fb03987e59bb40e940a6b07ae9f694efab34f2a8142da9f2912c098b7d1ad0fb634f04455801b1854d52b8d0e2fde09ff99dfb9007d1a89cb8a92cdd453e0cd05a697a6f9699c1f70f6643cae58acd57f2107ce184ecc10ed02596fa8ba4253fdfc45311838fca481c647a1a8ca78a135de1891f9e73f43a14a0b21c0bb87392dc7d767b36d2799d0234591f98d472933ab1855e1b9359a28623302ab305479e0b7ed789291ee29a14a74e175444ed50f73118a8fa7d116ea969c3780d4599d501750de960ed7eaba05f6f11f78ee3a4a2e6d9cc5d7a0ebf406767a27dd9e2a820f17e4f7fb68c49722a20a46db3126d46b4bbd2a5e50fc7c2b187d2fffcc6baa0187fcc79f7c85b0b25a8702a5e5735eee27199b5b47190adf3c50ced3e44fcdb589667af6c2a19f3c89fa88616efd20c55e3c5fb2ea9f1a0d7d0c85f3d0eea59cee1902668e2febff02983fdb08e3c20cbd82c88c99836706df02278e5246a709292c16ebe4b08bdb48a8f106472c96199b0d51b0042ca5a42e922cf6dfa2ef8071327d7ca1c0381fab70e2f5fa6a3a1e974119450b8e4ac2a9c93aeb758457d8f8368f3e0ce917df8c30592a8627c52fcdbf6029d30ebb9ce46cbdcad1ed708 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert341 : PLift (PrimeWitness 341) :=
  ⟨testTri_ok 341 5 18 0x3d07214d0e9f4da497a2c4065155697cf98667cf9543167cb7a25a2c328b0f9c2dd6498e97143b463ee6a828d68c28ed83f694e3697f6e315966381f74ac5153839b92a703c63a7c96c83c23e43af149ba5c7fb917f9dbe70113901ef92a5f03129b68 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert342 : PLift (PrimeWitness 342) :=
  ⟨testTri_ok 342 1009 33 0x9c01b166a2f8f0a1261efb9a958732a9ef127aa2482a703fa182e37f7b080a1d682a45910f66a0592c019d605fd3b79f4d93e0cc2b2b407de4c7bde73edab572c28b11bc5c585b0aa5f3f7c96495704bc8938212de495f7367e755277a276f5b6be89f5239d2d2c57a9beac032064801184a4d8e334283abe9ea33a091a33b3d3db5d5def337279e1496c8556808e09a4f9fc768a1ea2abeac380da9c1a51274af257bf335547248551d92a7209ff7b8f5ae33aea6c925a4beb6591fcfc6f486573196bb58d61a05dae7b85fd87ff91783d3b3b7d9e7efa1991a73893da26674a0a74d9df0b74935b6cf578256afa415af96e76b1dfe060e9405ddbd7bbcaa8a873aaf58b799c228861eee1a1abe0849fb972e287440fb3ba3bd654155ddd2db4c14979c40ebd8ebe9864cf7268124e6731d3400bc2aa1bfe8d114654817ff4ce81782ee8301622f091d2f6fd6d38f847da2eba53bcb911d6ae5d162812f857717c78aa2e18bd39a5f276ffc30bd3dbaf883288dc56dab341fc8dc0bfad421e3177776733984b03b10b5876e67b8888a50f9e832643654150a5168400b83e63250402c56e000be529f88d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert344 : PLift (PrimeWitness 344) :=
  ⟨testTri_ok 344 4621 38 0x4e69d5dca4df0c703d91e06295820b47e724b39a91abb7e000eb95378ee3a29b07f03f287eb13d0eb1d4b3cd2c8eb6727f8ca1a239cf30f7c5ffc0ec21c6889f47fd7ac1b68f17372a41e52230ee6b09707d1d48ed511ae0d88eb3ef64dff8dc3b47ef6192bd4590665d15cee1b1b4fecb4bd7bbd8d6572b8044f253a015f3c4c87c0eee33b49887fa451ebaaceff318deeda01482f324ce2f26652bff4b13d26fb21eefe70133acb436409b8206ef6c8cd9e34b471a6d195e70b316e938b6b539990bf1ecdff9f00ba37194b6ca5839b1100348b8808a35062e5054e89baa14fdb757d2996ba68606a873dd2286390dc44538278dcaf3703d968272c068a90ab7a44c7bcb1e29e761c91b1fbbb198529ea490fcecddcb7e238a4a55205c2a0fc44ee65d0a7bdba723efc5b47754b67746fc426d8e1a5819b0bbd502e1b1ae116592d6cb07b5e735345481be6532d5b4b31e01dbc0b678e0996de42871d74326ecb7c1480e584e534c95f4d2f3653dbc02d71df75bf8fef6a358f7090fabaed012552acfc76b9e3b01d0c9b5db90805db94bd95675c18afc349e7686e74cd008f17706a7900c984e3b7d4974ee256eb815f3da2f802fbf9494aac76d1368aaa5d338326fe70ac25d815919345d43c1d69ee5aa5aec4d8dbec165dfd376f97bd4256466efdd0c4475fd6ce6553deeedaa9b0854ac545a2895fbc2c286c7aa3b638c74ba7573fbc5155787b43 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert345 : PLift (PrimeWitness 345) :=
  ⟨testTri_ok 345 563 32 0x103f4f4da8c62a30fb97370014ab70eaad6bef15cc4b4a367d86c08a6630b636b6767a25d85c965374390dac26e2000cc99bde26fe635e0c4f5573271ed4b374749392f88c1b877e897340ab12b5152489e234931650dc17c33596c8c081ce9a3a593d4579045fb1b35aa7d07342e3bad0d9624a5af9d6047d64aeb63fe7bdf1a20fab6412c1a6af9aedc820e0e9ddaf63bbe5e749b50a2a8f6ec57d187554b808154deff56aa1e24cffd31009a9931ce9d5f6681be6a375a5dee427bbabc966ce8669517b7e11485e4f28c2e151783d82358947da9c7266427fc61cbd9bbcec072c49a77fb7c716d82ed861b5d35bd8a6764be0798777cc9003f23fdc0ceaf4f86bada2cb48652139bddfd92cbe00774cd6477c70e2ae315c8f549317e16923641e1bb398d5d4f17f9f9b4460eff5b741038451782a38e41b75f996d20001c56a31d0a5ac52060bf1be891cab8b3f0a9322dc9e54363ce04ba37a278ec6fdf8a9c681a47f59e20e19e6755dd0ca6297721c2c89fd7aa6eae8101f8d2f8bbb385833c75d476f00412aa0e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert346 : PLift (PrimeWitness 346) :=
  ⟨testTri_ok 346 29 23 0x4ca33432385728538346617b1189d9cd0a2e040a9889db1441ae1e9a54390081888394af6bffd2d6cd0da4e361983b947344d72b2affc3b76b4f7fe0b37fb4c6aedb36f211ba3ad6e1c8a5e531e015c0df26b7586baf6cb649137b881c238c745abe31bb837103475489312dcdb3bab2f0c2c177836a3589fb0c1358bf1dd102c2abd61b2b3c9ce1b78bd218ca31bc3f54a218bcdd5e5a376747c0c905b82d5d52af56c9771804e09086f56900d2117eea313dbb1ada9905dbaf8610ab635f7b9b753ba0dbf32c177fc5f2abd962b876f30f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert348 : PLift (PrimeWitness 348) :=
  ⟨testTri_ok 348 3851 37 0x1732848e5b64db4c2aacb4059e69ee92c5bcfaad61fb8d070c86e06da9cc0da0b2e3feccb0d7554a32b3ec3b6f308a859a319515f5331f3e4f57d1103aaf1703c5735ee728774bb3ba8b7438b5ed2c2ca7e768ee7e9329ef62f756bd2801c1623a190287fb6a93b010f2edd3e942be371ac82300f93f0379c03ba7edc7182eb876dec7bae3ea57ec0d879d017580093d4d27b1ea6f8c221aa4d2004188c39c6ceb5e24656f0fe215a7c32bfe3d4336b95f5250ac79970898b57de51f55bc4e9008e74799cb81a3c3c59cce2c5d3584f4d2697197349503bdfecaf7142de4feae6da6b6cf393c55e502ba4561fd6f8c82013524362772399cb9c0c30503a0e40a3df02ed50b4eff8e00512a07f776c2b72532e21a129bfbef81fa5e8d8e447435eee7659ef6f49c4d72541e28c84a156e961801c220b3d3af2a51b532ee42f730010104d4c4f8e9e38e49cd5094179c066a9aa82ed10da9b8740320a1f7041b850993533d32b2ddeab063f6aacb580e5fe0aba9c065b9ee3bb5db9fdeee806e362bb3fe06b0b02e477ebfc0adb6c7ce4f74efa68ad0a5bbd0456e0e9e23e5172019debe14644cbe986939fdd8b3fd18b7d9cece58114bdccd5a6d5c6cfaedbc083d6dbbfdf2c129dc6b889db599e9091eac1ca8391e5494f12f66b1710c8ba9605247c92941d347795d44a83fbb96ceb6d54262b7b7946650405fc5e7d93f0cdd0f493bcfb8252 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert350 : PLift (PrimeWitness 350) :=
  ⟨testTri_ok 350 4271 38 0xe7b97872e99516b0ac9581f83684a4082bb214ebda3642210cf407e03a0d9b5b9f00bfe2fa63ecf35789f88709fcf65a447b955aaaeea2ac217bd61694022acc85bcbfea5d91082405b244532a54814009dc75bd304c6ff98bd159f8f0fa8e194591512a958f6305e5981784469c8093b1bab48c809d6f66469a6beeca1ca095da443ce751d96f0cac9ed35c538c40929b02dc5f5534694721dee0aabbc8cb095614440b86d1e8e52912c2d469ffc5b3717370d0585f3944a8f5491299e0eb0cf56938a1b8d50bb7ec54fd742e3ee6cd70bf301ea728680d0cf61aa0599bf6842429f1fcb4611f19621209df528001b5e81d8dc41ee35d792e9ea515c42e17254c1b2ed7b1e927f64386ac93a8318ef9ffb2fbee01982ae8c7ba95f352fc96fd63e2088deb61cc1d995b929279a20e6531cd8b86918922b67dca21b3893016101505f00fc1c6d47b9be2f1f01407c8cdf6520db23b8bb514c108999c018dc85a5ba080fa91ca9830fdd4073127885c2d56b83e255dd234f6c287ba45919c242feaf34793975ea14db26f34b3c40a55229c1a77fbe5d906641d11be0683e28458a8850fecfe215a54478971a6aee9474b7ace7a7c75d7bd9af05c70057db1c13862c92274600717ee1e8c5cda03300751591f5dcdc586c8d67ac4bb1fd1593dab9014cd213c393ba0099a42f3cc7feef2d4e181d5353443cff30d6b37c8c1f68089f5869bb6645ff33cbefd4e787906a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert351 : PLift (PrimeWitness 351) :=
  ⟨testTri_ok 351 1619 35 0x22c90e3a53a7954e41b7a4b0d10877f93909d15d86166d2235151fe93d246d496bab7b482915dadf770f33745f324c309d2e5dd9182020dd9908095fe623f1b76a9c6bc6eaa5df138d1598d11da93397ae6fc66392f1eb608d18762fdcff487810ba3cc4bcb9ee036ca5f3ba477d446fd9e8aca757fdf61a2b96d250ad5f0cf24922d46017799fd29cedffbe0705249b5ddb57f98c072292b5873098b11f738e8e4429cf2a05c5902833299317a849c3025a7e3b616324e34f2f707eb3c0a06e9609cb77b96458e8c95e2e3aae3f1b910069e26158b0180327b54123c2fb31f30a3547e5e63e33d4b24bda0e91836e7d460b734f7e752df96e64d9b22c005cc256e8dda00e3345463aef50bdbc1739b9e45e4ce73d1c8348c6ebdf964dc9af76f29d548dad74f0c7a74b9269a1aa54d89b6b4f210d33be78d77aa069ea077c4e0686d4503a9bf6fe2088cc4af866583a66bbd6dbd8894b8f3aaf86d06b61fba644907aee286d93dd979d741e50d171e920d74908fb6b84109d3b701c9c90c7814d81e57a19f87834369856c29afd98fcb7a323adaf2f21624aadda01aa340cd3eea8349ef001ddbb5800ac50188ebfd42886891392e451c94edfd714fb09e5463dd8695d4ffc1c09cba3e79d39a742518915deaa (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert352 : PLift (PrimeWitness 352) :=
  ⟨testTri_ok 352 9661 40 0xd480db18a87ab77e3bd68f84370e6d91a5dafaa067cc78ecd0784c30afcb5b1d25f0b49f4a445a47c5628679cb8da79cc04596b71299af924546b15f476a5199c0f83e5ff71c9f2163cd176b9b2cbfd4733a711dfe8ff5aa2de3b4c6a7bc7b94b545edc536213ef60d3de14c7d0bae909cbffd962c405c69604b82fabd5bab80923c6b21c0edb5413e5250d72bfaec48f39dc16b46879b9d83071359936240464db5836eea7024439fe17ed7a100e7bc31b3cc24a731405d176a011b05aa43ce7a7818b6519fdfe6e659fab4a486655116f717663c378e6c37deb7b7ea45fe84f0b7f0c9d95f7227c4bf29480a67c97ab50bc7a4e7cea5f3f2d31594f9b7662f5a643cfc69893f0e3501203ae5f6392d959730d5b82717a4ffd01ae1ccfce873d533fa3bdacd63951cd142e9aa4fc010fda99b100ff7c59399193b7d3ebb18467bceedf50c5d66aa68ae5f8de2d5b1b963a17f93792f9d15992914f45a2f671b02158527e8ca2aef6408f1b406726d5cefd2f75294bb01704bba3d042d79e5a34c9a6b5126b0ff2663e051f7c390cc85df295d82658dafe65aaf8ec68c6026c1f462374a710bd14c0d6e9c2c821ef823f5aaeee8a6d1f5d540190f2dbd4073a6fd568278578c72c330b388f325ef42009ed0d6fefe6a1e67eddce4126d65892f46c4455d032f73be8cf8b7cc3b3bb779bcaa9e5a0e99a1b0cb1cf23d4861a249a5edc88ecb36f084e35379fa80ca5366a63ca3008565a55f1d7061c4393830105b3d0ca261e5cdf64962fb4962777168b144299ded83ffbd2f6a8be59b7882023c8bfcf74d136 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert354 : PLift (PrimeWitness 354) :=
  ⟨testTri_ok 354 4877 38 0x746058ae810e83c04c7bc44cdfebf2d93c534ce595b895049984f9295a8b01a378e85290b76dcd0e514decb617071d78c08aedbdb6c2574b3091d3035e19b4213359c07f220c464454a77de7b1b3c8f43361adab56a2193c75fe5e678279ea45f70f4ce0115cab46a698ff70aee98acec205ef79e195c606c5b2e2dff44af5a9f3cfba8fab5a92a1a0995accbb019924bd0145a46d452b5f7bfe68d03565e06eae5698d659c72d25facff91b27444ff0a68c8b58a918f5b4739fdb94b296498ac5b8df614daea2036f1ce351281014c15e9df6169a4a64b6e303e2d99b5c1ad842c2c97512c85d08430a12f2ebfbc1a23eceee36f9fc7ecedc0888202ae9333c5a1270670ab18fe75f523047b119e88d3709150035f74d1ab4f9d4150353e59ef78f6f65369cfa56ead04bd9a40dafaebb0829ea20f30110f5795fb961266d8b4fe50f9ad6626a5d9d62c7dec0647568d5c469dec11f93f658caa9874712b817c00075c38c9f075fe58873f8430dda798142ee2f65ca8c9f49a30646294e745f98aac92b35db847136a7aa2d072e60fe84ba600c70f84c7f4bf7dac0b22c0b62339e68853c6a0f2bcde8b968cc95ffddf42dd28ab3e5ae984f60d513a87705159c211cc03a3b137386e2ae782dff8d04ffbfa7c92ac066c61d0256bc69cfae4834fc2ab98bbf90d825d4d706073616844d7f45df0cbc7f34e461b3defb6669da3e83d911c0976b4cec394d937c1bdf3a0a19b2137b1975fe7f8f08463d49 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert355 : PLift (PrimeWitness 355) :=
  ⟨testTri_ok 355 2003 35 0xcc24e67dc8d5788c4c382d48cbe8dd5c0e5c25ab2c8b04f18da46c54cb3f3c8bc238ee9a7acb10db4c57698c0a6b65e117e1334cb296a575e5366251a5ca238d735a46d0794baf86e07abdc3fb22da2679e8e88bd20bfbeba1143c33a2755f769f7fcb436c3c56074b65c9025c95243f27faa33b9e17743ad4b0d2e0aa28f1581cdfcc4369ddaf6e4edeb0cee9832c625f60c98ac06b4a3b797b00eb8025b4d12b770b0df40d02bd894f3e19e6a88f0a01b1d4a7179a66b6ae6a5a1c39f6ca0a2c27eecfb8345d0b9e9c25d6165226338da69b8e76753c8a47590fa779e49a6ee317adfcfc065153ca66d4938030532229aa560a500f3d58029255fb128231c261de0e70075d87c2746058d7796543804095bb96de2dd085ccd5fa2c5a970b56ad4e3062d74341266794b2af43df8eed084d3ea6b2e96022c080b53f61212892843acb12c99e6ee2ac889f6724501c39079fd2f4f33007b9cdcb98cf3679751b9402c20dd67d29c077228bc991ced833c0e6fadaa6ed2582ff0c60a1babfcc096dfc9bce8aeb940f3a7e706ab262194a24304d9de694396408b989d5cc642b883849c19b3588a8e52673dada26808673a6efefff6aa2d6f7bbed566a216731ce1d7b38c30e60e642e1b72e5625b2618edbfacd581578072030be1bfc740264f2cc6bf0b3186f7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert356 : PLift (PrimeWitness 356) :=
  ⟨testTri_ok 356 571 32 0x2cc274bb0afe414cf8e9085dde5be157fedbe99f5ee25a05538326e8db5d8d3abc72e0cb520272ef674039867bebf7a7bdccbaaafb8af480293152fca6f978b8bdefade0c94f2475dafd711d415eac568d06d8b6928c6e6ab62ea7ad040e6d57e67e02dad3e6cfb0667d035ccc65ee6153c49df8aa0bd805d339fa1960720b64f87dfc5d3f7ffa76fc282d0eca507ae9941849d235ab4e7ff020e8575b8ade2aafc60fcceb4e201a23353ea021c33f9b034333461d893593b43060906f3bfdc5ab2f2b4e13ae5a2e7fbbf686e15f31720889409efb906d7bc77df661eee45f1001273baaade90da43636c451cf02ad2d5e43d2136beccddf0f748675a7b7d2688a7e8b1b95905ed20b62cdb48aa145ba31573006ab85118873a4a7b6844e2b36c8269d64a60976b1dc2f86e222d483a6352d1e4ffbd895eb028ec37c26d8d3b5ecb80155902b37d6cbfae98a0a661024cc1802bec58cea54f0210bf1063559cb99551fe5a87ab6f53bfc43e2fede6f081f33900e2ecd24248154c4ee9d0c5217ac05dedc844fbe0eaf932e0107f82c93199b01ccf7c1b51 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert357 : PLift (PrimeWitness 357) :=
  ⟨testTri_ok 357 1361 34 0x8cc20e34a8b7c26fe26f09aba280c51a6ece57c0e93f19d4d91a51d415a602bdba123cdd571ee275944668b93e7fc567b1d199388d5d855a19e1e02f623c30c23e0574c0d38f2499a45fc353eca713b9aab1813dd7cc592669646a5ae5369c91b85a784c9065527e473c6f431d7f8dc03b09cfcc402cd0e8f37fe253580951b781d152c847b374c253ce19f358f56c1a887719006fbad22c04b716e1f6695d81d9a0def96fbe16f95dd9764b967ba4d6485192b43337dd46720c351501fa918517509146a1b38d830dc2b3174d048630c1ed4d10cdf7ab60793e9c70f61e89f9701ab9eb111166fc48bb7d9b898cb8dd2aeda7390de260cc6b123b43b6a5d91156657a302cd4f8a1270672c826135d3a89f56899c0d2c6f3616bac5ebc3102c7ffd7cce1aa6097a5d6b9d95ead70b1251ae0c9e562c127c7d4250dd6db4fc85cbf9af891423b1d3185cf08224178087e11583ca0bd03ab7686e3af2dfcf98fa53411626dad28a63abb3135900c28a60a2a97500c6b30169c6b768ed17a1c6b86ba7a29f7ea4114355049539cd4540fdc21c95a94ace83fdf77722a69b754bbc45c4a209bef23ae56d77f37872ee8f391937a38a675950c869772d3fb12652661d1ee825c7b5cded8a83318f37a86ee3f5 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert358 : PLift (PrimeWitness 358) :=
  ⟨testTri_ok 358 3109 37 0x2249a83e1d3aeec0bfc89a1e38d3a6b7626a5dfca23f3d6d9654ef5c91864a3a87d2f210a6bf76af76c7a81ac42d81b1e08025ab8deaf9895f7618add7081299a8f7220fa53c3df79872e17bf861a25b6f99947522de7bf9797230129873ab4eacd6e031009943dcd7605f02dafa8f2519ab2ef4fa3c50c39a26a331bfbb7749f05f1a001cb289ecbc134d9f439ea44fb9facccc971bd148f47bb56fc5ba9e11b655c835a469334305ee952e0cd573a3e2fc8130945775aa969f3c8dbb7997bc049fd70cf7bb05a693eb21624d03d751ff5df89d0afb9c5070f195f71812d8f4c8aae842bc44c8929d543f77e3324e5382d10eb2bf63aa7c4df452f20f5828c8a31d1e1265bbb2e1860a0ca972951c39a5283cc0dfb51396f2b9281612469061dd65d6968ff244b6aee071ab0a5d0302661a9016c18509f49f11371f898f346c0f7042853b8dfd33173febe4e1a2422e2f116f8a7410799454f65407852c859cc1642dcb06dd65ef39b441ab6e9c43db6fd08b13e37e474223cd4a73f6c9ebcc2b0afac3c864a9c7be3793f36614996cad13a7c766530f0b843b7dc506a3844073b4ad8c61306b4cd47483b84e2fcddcccedd21e4b873b6d1533ba85e5598bac9c3649ed297cc88f5cd974a31b3e9f86d64fa3c3633b1d4584e994c9267281ee93fdfd6fc8a435b9a3bb460bfbbca7c085ac6d4b0135c73de5a4a4d1e61ddd8fcd01a998efc2473 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert360 : PLift (PrimeWitness 360) :=
  ⟨testTri_ok 360 5011 38 0x17b26b34fe29fafb675656eb79d3e10c43a47b09c261ed6f4e9cddc1f712e6390100f6bc4cc9185bc3131a98e98e5f8ca26af505beb0abf71ad905bef7dcb0b48dc3d15aa8bdba00003294f4ba8898e3572f50a5a9c482235df0613e79c0b55d8cb037d8522620b8f8a60ded4efd0cdb73ec67c9f346a8c3e3f881d751752d82c4a199136f288a393c7f66949776b2f385c3d385175c05690e448407fd41d471105f252bb27cc79a519a18d5b16133435c986fd1a2c697d28ab51e7d6e5fcc3b8d444a1bfb339bc2f618517861b148f2bdd76d257c246cceab82338720880c03673b6a55a5cb6c44c412d3758977be3c80b57160349f835725f0c27145b82ca18cdc7981ae56d15c7c6c8769f30049e11d1efbc21b62c1e554b14da3ea18254478e225984e15855614112ad8bb616d0f2ab335c55b93c04a891d8c1e1e7a349fd7409189498dc5a678e24107520f0a01fa53da28ad3dc52e2c07f54013cde88f010448d94091673b6d2a1184a6fc39ada61cb0091328417f170741671d3ff2544a5314123d145dac495d1f60ee4696ca4f1a0a74f9ff8b7b4287b2bf2d82a92bbcd96f7fd5da8f0418405d297e2b65f383583288bb601b8411c72e8a089cfef232c86a5c33b05322f083da3f78e2e318a46527b66f11d8dd1726c6b6205efa9e802adaaba3ff11e02761e7b47d4477276bb51efbc67be67d0bc703b1e0f36d43558b3b64921cb4917e28ea93b16e5ad3f6359e73737a565daf1c061a318d3f91d13443d2b46cfb5741b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert362 : PLift (PrimeWitness 362) :=
  ⟨testTri_ok 362 2543 36 0x2da5554159132a688bdb21531f91e018bc3a0cda06f213c4f537f0cd531b9d555ac39b4d900fa5372354a895105e0c37f0296d0ab48eb9fa2a920d8a415a2f10aa5a30fe5a1cc629b2ddc823395041b11a8af7a696867b8ac2014ed15fe1c9cc32deb5074453e3d50c2614db3417a2304435b0ef330983ef9768737e295544d9af4e9d18eaf1d07631292c417d162b8d84c2a5c0f9b80335b818d0a72e1adff42979ce25598e3215e8da1ad89499772504202211920aea5f1b99d09727ce22377ffdce47fbb81e2654078f43b0cedf9961eb72b0661e240af9c307a0c862fcacda652aa207ce240768671c5610b37751beedefa87389a76e4fdd62e80bff5b5a750894b939cd2dd337a38b30405789836e666b9d89a457a52ac744d6ad4c699fd85839ef2ad845f9fab39af1ddd1e960c959a2e072a530b530d2095e446d7f7ee7fa63fd5026ee19c0a07c97cd90c7376d293c481f57b2d2cfca3885552a2f79915a0021077ca9e9085d278062f06255ad54755dbcde7cbdbf84e5d0c3fd06ace515ba25ca3c9bde3a382666df89c82ca228245868d7246fd0f307a682dcf5afc286cc1b8ac5f8053ca0453967cfa8d6d1f0b4375d8e32f508100cd40bd53fb9ef8d6b9ec1b2c9e7401420b04d06c6cfc645c8148bd8ac8bd39e04a788f4b5de4fcb3f59eca5cc6f68285dd05f549eb8afaef42584869584bd1988d7e499ba48 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert363 : PLift (PrimeWitness 363) :=
  ⟨testTri_ok 363 523 32 0x36b2faf4d334a04df6a175455df0ce6f988be184498f0365ca24fc946fc15eb81c7c56a5c47fc9cf1a69ce6052147c7e2858ad1dec39dbde1af5a196c7ce920cd413d74cd56706d2e597cea580060c6378f2de285507052e0bfaf95cf593afcbe8934ddafd4477c8c73ce959f85bd448569e591f59df2be3855617a9716ab964b0dfd0325a58e22642cd40133e0f4e224bfbd311729fcfd17b916ceba3083433b22cce311d95fb9995d473189524aa145768788d8654ed49de4c27d62a0c9a25ca31df8f4d2ef64f2f9fc9ff9940f3252b14f24914ddda3e455d752f8c5799be02aa7cca8e4be93f7c90043f6fb0b1c20397a5a29c3bb41fe3a1d0e5508182065f488eef98b6672d939ddd2c37fd814179fcf798d28a273fe495c04197578dd015e517111f4c63f1c24311934238ec8002a5f85680965ed77392dc8f261f28676cd646a8998f5e1f8395ad1711c237fbeab76995a69934eff8cc37b49287c01a0779552b43892556d817fd0e542ce7646593eb8bc4e92503ea51ab495e6d7f7dec90ec0326df2a4a1faffde4abb5d7b500e1c7265d6e2156f5b6 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert364 : PLift (PrimeWitness 364) :=
  ⟨testTri_ok 364 3 17 0x123d1fb1485a077584cf1cb510b23b85470a2b7d449b5c44a83ba06da99b9a6e3a71db376f06b1d2754abb926d63a4dd228e10cb68c341929f3e3a96dbac26f598059e41f88c936de (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert365 : PLift (PrimeWitness 365) :=
  ⟨testTri_ok 365 5 18 0x33143b9020e71013db5ce57c0de1897079182f58ffbe0de6071ac01cd707fe29550d6660c146aee6b1e0f2b788287df0ab226a87ef4174e421f57e745c3a52099e4274830f46366c9606fc4362e77b340038cae842a6219792b4982e56149bb7d3ded57ea00e6243c8c8 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert366 : PLift (PrimeWitness 366) :=
  ⟨testTri_ok 366 269 30 0xaff335b0c34efc8f19aeff8c91aaf1438b4d80221253e73f810b0ad9202e70a25d1af6b84ba0b786a384d65d64870030433c9d3dc5c01b9789989926ca0d50c4a5cf241f1ba9b10c406b618a42c565d6a0dbed70b2685e8f85f3ebc99f5f2c066c78948a9bb89132460bbda2aecf0c9ff1695b986d86950780352264065e47122cbcc4f7faa0ab958c93c8496095d00cc19679e463d40ad30c95a5e23c9df5961ce6730824eb784be24937270e3066b39f5ff6a62f18b605c7fc3c8e629403b2a4294916fe7cd106acbdcdab67d1f44d2b2b3ce7e7203abd5c219ee8c87d03ca5866fc520b2933f24e24346446e7f0dec53694fa230905553da74ac5fa0722e4040ad3c7831b340fb3c9e504684643fb2aa06a955bbf350e279614dcb6b2ecd5c1af011da5e210b73e22585471edf45e7742c5718d1c327b7f9708dbbf26fd8b743fd2867be544b25e4a70f0b6a8a41bdfa8b5db835ffe3a3e0161af7b3bac3db1b43aeb49d2c5d21b5fc1b0770e1c67ae (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert368 : PLift (PrimeWitness 368) :=
  ⟨testTri_ok 368 367 31 0x18b44207b887870f072f2f399dabb9f0c6e6747ae986e3535479e28d3d2aab5d7284f20df02db10efde71195eaa24f9236f4f5c6b80c515fa761543628a894e4d2da985f581c082046837ded05437745f0d3335a1ec125e0e6294741c78f79c992a4d708cc72c70741dcc84a1c8ee9be366fb87893eff42cb088fcba7f836318947f857b299e03056f3c65942a675b4f2ab912532351be0614f1767dd6cf20e32a0700f79bd62ffaed48dd6ae9a52a3a44d4c9a3b4a9890515d8aef5a75147d755ba4f32c57902763affb48be14f57b44686b5377e546f0d5cd792b3c2cf4dc23d139fb99b6c50324619bbb8f09094e32e44be6eccc829864001d6029eda0890c0c381024de6e7436662e2279e3566eb60e7ef9b7537d05c6d7f118ef8c500e69278911dad9cbefd47653cce05389438b7eb7eb4dbb6469d356dc9a3777cef028c375ac7af219cb6f99d04729a93b45ac6d050513416adca74260da3569c4aa508930f9afe7906368cee2106a892f315fdaa581a4e8bd0f96e438ebe0632bbed644cc311ef3c9274 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert369 : PLift (PrimeWitness 369) :=
  ⟨testTri_ok 369 2357 36 0x18b40348fc4958c32756b34438af0a0af38aafded0faae219919b68fca2720842ab5d843c4a0422222e2e4bffd998a702a922c15abe07d87f2f9bfdf017766fd7d6c6e9526d01d7f7ff7143b58d13be013c33b71da40afd23174b6a93fd0bd829fd6bd2cae502118bbe66ac7a38515af4354234f09d5910ca050888de9549df92fefc64d711ce994a888842cf03826d1e84132de8e2821425ff3a52fb1b11e60e859089dc9228c4a51167e930a6ac3770db7e2984c6edd9ebeec1facfa05c1fcd3c2322f519cb1f2a9cb4b616bb5753567623fa793131593ea8115b935064bcaa9460c6404240f8188877e10dd38d95b01282a8107885cba4c532d7d4e559844949e4f575f55bf77a4cb8695a42bf93e3ba6a9c65b6bb363ed4cd68b21c77c0df5a2ace2cb39d559d06092e0475c5ef5d540c21d539d89dc3c461697b0d8a12374d9fe856102de03bce28c4674c4787090e7066744c4c878cfebae52ca5512a437c1302fb1d97c501b6ecc5c72eeabfcd5eb37bbd4d096ae1b7623d545348e82ee327d4736f418021979fdc21a27ad36e3fb6fc8e5a4710b51a6fe11af88e887c950027c9604e71e529f89bc74e2220b75dddecf91242ef9214056b852f74324a9162e81602c7d96b312abb65825a7ad48558b86efea27ebff8ec593ee718ea4726436fa6b00ec64cc3194a326750bfbc83a21257a71125f5d046404411b2218edec59fec0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert370 : PLift (PrimeWitness 370) :=
  ⟨testTri_ok 370 5563 38 0x144605c3abdc2bbe34fd32d9d1438d338e61426c3fd9f1d6abccfc77ec4e679e3952cd47ab0ce0256917b0f1eed27d92181a8268fa9e796f70991b8bf828caff391bb5d160542af8ab677f371e8bf2ecbf19d6473b3024bc3161855be64a9361cc4087c1f46b9fccaa6bbc52eabac7507ef3709b4f56776b2564af7d676a287a9e11d138dc41c5642a285792fc46a5d37200525a189d81e1cee6e8a75143dc231235c7062e7301dd640ffda0c15803babd68bffc61a27b5732ec9af9354fd3ed1581ce9db3254e5d8a84ba542e34ca53fbf6d24899fac3bb80411c11dd92cb32827bf56a511b5a3547aad76bae54dc31ab4d3d7216e539d1081335d1213e7993b59ac2b5ad15566fd8f33993da531a124ff71eea9c2ef098aca1e994b468e61476cfd2a5e0df7ce734369dd42a845cd2e2c0752c2e823a36468e7f1bba236988f936766fa14a334091de74e58e025e0628d5adada01dacf46c883a89b6c61c43938e1c9b7460e93ab25915bfb33a955ac29783b5c6a44900f77b95e8d6cb8d4bac8da2e7e503b72acee93cf5a791caa2c622b61d48cf691993eeb772726fc9ad3388623baa3dea19970bb7537140c565895b5b718c9d845d6adee13580e587a25712b6e4c76ef5f9966bcf665719f24bdb9dc78adedfe475ae41110aad57c3f7095afced032391ee5d6755259624d22b070d7e0f68ccb8fd59a6d03b0647cf83629a0778cd4e8bce06b86dbbf0528166b0d0addb28dff1bf72719696579493f03202beb8713c6b2c2b831acad43a375d8a3d61a1dd795538454c503fe93c843 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert371 : PLift (PrimeWitness 371) :=
  ⟨testTri_ok 371 1483 35 0xa61902c06d0846e60de3aba93f663305bf2294fd4bbf8eed6275dbb215d9ead878be87e292e8bfbb391920a5e885c57375eb58950e3199427d021f803f76d46bb3fe91fd51f55798b6413de739c72ba70a4f61345fcac41fdec42212825297858f638558ff4477b46f63de9bd91aa6c4d8a359dc04a4faf640e0b5e50c1ce0c300030532d9f7fe771b46532b89d41cb37b3f62ddbc59bfb6e3c26be26fd388a0ca648b58c5deae82e6ecb5d100a6aa8bc529f9db1a2f259033d424ce87c0796f759e3c139af712d683314bd49ca0ed7e52092c6b681cf20fc38346d227dd7275b8a003af632bc4ea6a7f58da4c863571b1b732cc527fca2d464ed635430ed2dd840dd118fd936405cf7b658fd90ee30ba6b5dfa23e01e04a1a0721252cf2e7204b8868aea5c6f72768e1217e5917536f11ee139915c32ff8af791fa77532b40f679d958fa4b2a1062fbb8a6d8cfcbef0a22c2fb2bbf35534696a316fa2b567b579cec5abe0b62f0f79a05dae42e8020c17fb142803f8cfc4deee0dac2c8abf44d9388c36c07adc77c5a10fd97b32b6145a2e52f9c7c935f3c1ee2d6d153fafdff0c917df9f57bca5ccb357cbaa90d2ecb008d16a86b4b972a9129411158aa7f27b7e456b5039eecd0968e7b2e5dcfbd8cc40c20f2b1877503ad91425c7ad74cecc5f3ecdb46fa004c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert372 : PLift (PrimeWitness 372) :=
  ⟨testTri_ok 372 373 31 0xc4d0fe5b11fbf36d6da33c335178c6f035c33e842ff36f34843bcf2bc44079c4785bc7e64aff9d4c97683bd6d3b1ac742993f4a4857712d12d350eb54d68092e286c9f33bd406fba13c90360e8dd30a87df3fe05517194d9b0b2d2a51b792c324a89d8af74272a8ee4beaed8437a8787ece90b37d981069679298c74c6e143c6447de7b0235cf5f2d76328c9c49b0edb9badb585e399f6cbf4b9c0603a7d90b4ede27173e2f7c88eecddbc8b8169a755d5e4909638b54fa4f70575ff7c1ee80c6b7ae73de7e8451a7c8fa34635cc67996eeb53b45705399b6cb595e8a7ab162143fbeb9e687a139d4c2cf8d6179e08891000c4308c92e23424dfb87817768c8a6bfbad66575424072589de8f3555b8c93f26d23969c326172ad1a7f4821d7b7a20a69650f4d6fa8e9b69c670262d0d9519a2b574832346f74842c872823391d983f74f1d0da5be94ce39975936e987f95261a0dd3db752c72f90cde999c9eb3e6380537b6c168677805fa4c57ed405532d1d109d448d2a2012500248626d9dc9388d34ddf9fc765bd4ef91c7de (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert374 : PLift (PrimeWitness 374) :=
  ⟨testTri_ok 374 887 33 0x4b042427ac4cb934250cfc536f7e9bcd91c559766d112195d5095c0b8d803ce432da791b853fea8911ad6ff26047df9593704306609a1de13ffbdfe59f190abcda95f53bad14171a155fe98ecb9f41bcbe981196ca06f2b1de7bf1a6e7973574582383c74c774d9f4618feef9f9e0040cf61b53163fec8f3a2c1600b22438a8d0f06fbf56a8b1c44552d75ec972695fc4c68ddc796b5bdd8eda802a7af870975e0d1aba83641d3e9c41f9b95185f2617aa44152275645bc70510cd8cfe5b0d40d58b30e45b31b1a37db41f6a55b9a4e5ab13858448839c71ee780f13239c11257fb7d763fd2f109b41b274fc55f74995aceee590fab93ba844c6ca881ba0925490f7a4f61fcc20513ce0c8320a22aadb2c5b7e11192ba00255a94e0dd7af064934eb7c1eff5be5fd657630e10727bff7e6f16a5f5b52f147da895262cc4268b9e2d3f1fb483c1ce7cedc94f11a2cd4037dfabd3d72ae586abc6e47231b987a1fac9197e6698a7718eaec2617b269d54aae168779bd953d164af234399c544ca5b9c468eea29e9e082019280787cd03ae6f5728f92e886a3ac174ab6e7ecb0cc6b133f68128aed2738989275c9981c32b04efcce3d63978edae29823a992cbcfdb30ecb48b996b515088f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert375 : PLift (PrimeWitness 375) :=
  ⟨testTri_ok 375 10141 40 0x3b97037df2966eb9a286003305ed956a342a2c292377211f8e769c961a9b7ba1f00f8e54fe9f790133a163680df078d387ebc134678f4f353dd4d167b58fa06e9c23e54ac26c41b56e35d2de2ed7bf052fa3245cd849362b05f28c443d16105d420e86c6a627ae4e20c1514109175b25039effc206b802c5b736822c7077c124b96d430a4a195f17ad115b435fbdeee5f493f8365e7808913dcb24a910f09ac6c0880212b09bea60f095dd2eb941d4150f58f943d3303bc3e6fbabe5baadee74af9c163cda2e0cce3080608c30d319d60377ac96debb1ad08b48cf0afe00b6b524cc8d08a54e35c6e76d031ebb0a2c6f053c3c2382ae0c21ad812cab0415feeb8f54313a9548aebbfc310b44eb0373833ee595f2920e3356cd9436d0d44a0288605d7b4e2fcec91cbd123a8597222c43c44031644c71371a618ab3f4ce3cdf888b2237ce9d4c483b16c3d36ab6087e7768c00defdff54a1ae6b301a03893485aff7434aece285d14c82980129730f861adee4200c719c7fe98d3d211e16e66764af9fd22431a31a57807aea4707db06b045983eb8480b9155f91f4270918ffde5cefe09e8afbfcdf5e4bc63e5552af00bde9895d08b83fee3ffc66970a1d1c89392b5268ea385e1e1da6610ac41aa9905b4f68922ac891dc743a24d6395a40ce6df8e936d7dfea6ebe34eb8c0ca342ee1bb4716ba18e0fc997147ebdf10acf7922a91e3e837d7f309c884918449bef441a5b1079860b40f8afa2fa207ff037b45fc7f8db3ca3686798b7a9abfdca0d546f1b676ddb472548f186a749db5262fb2c0ccd029781b29d5860ebecd672865ccf8f135d3b1d66e60382a900b4d2ce99d159b31a25bc0c965bfad42bfc928225 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert376 : PLift (PrimeWitness 376) :=
  ⟨testTri_ok 376 131 28 0x1896ba60eff9e987a75cf3132b9572f9977c5289cb504447bc859d3970b10fdb0de75f6f02d2d3b43af3ff4c64ef55f68016259e938a66751ce309ec5cdf4205eb3cce11c70fc0f8456214839b397a911b5e56d844ae47c096a7e77090d045c12e769e5736e08d220d2351e16307ffe63afcfbfeffbd5b70919185685ae69c93ef584e864c0ed8eaa9193398c1838c5b02589d1e13c11921d32cd68ea4972dbe79ba4370fdc904e9e0764dbb67ff45b240a5625e26f5dfaf33eb863f64a488c611c57fb7cd5cc13c7d0d0cd6d514877b9469bf417f7de12aab720e8dab5d660fb9c4e5c3b3a09245d9d6f82a7d0b3fd94150ad3a7c934875fb12c00bf5d9b266bb982a08a23a1f0e0a29503ce2555f018e05871e12f33c618bd65bd6e787801734c4f9d8dd53f9ede835329b194c6e977587d4a830820c4295866855557cf8d45bbe0486236037a3ce28f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert377 : PLift (PrimeWitness 377) :=
  ⟨testTri_ok 377 2791 37 0x885fc1b3a20434368d78e73bd198a8f33187fcaf7a05591a3380aa01afd2a0c1640c79635c00aa581bea38b354b2a3fc564f6a4047d168cba89aa4f31d0395938226c7b7cce71e5a2caec8048cdb4bd7875435660754d89c79d929cd3ef57408f6c91695a22503ef37e45fd318bab5ae18ab96a77404e2608be0d5b704c3aeff99e81b87afc94076e0798333e3bea3ab460be76a57c56dda7a91200aeccf49245462f6a37035894c246bb63f9f9296b7c990cae655729f207276cddbd65564681f51b5beb41ba6ad1580060172d0834376fe4cf1304299c6cdf7e15956027d57b6d055f830be82df9ed16b113cf9ded91ab43a06dc70a830225dc5220c610585457ef5e0121080bffb2ec0338e143d7f4c3f162ef5cad3a683b8904337f7f37079e297aa1081f99e346e718f7dcf514c7ba75a7e81ae1a3d8fe7ea05f0ad61c3afdbcca9c360987d3f8d5a94dbe0d601889052e55a5022813eb5f45037d32a996efb2bac5ee361afa01aed7886de605f653f48d8d8d38cf279925fcd5850564bfb65db0b2a6f3cb8831125d08d9a13b9f5edebfc3965fd5e6266f69fae78f3cafd694bd12d780282e08a88ad614fe621e1814bf0605e7fbb5727e7fb6a5409503e9500996c380c9512dc63ef971b0e71a6428dcf159429a1ecbabea9dc5e5988b6ec673af4629f8d21174b7da3f1ea87c86fee8d183c812e7b0284caf9c59a8d5484fc4103156d5cdfcf557adfff1515f62a181540855f9ed9339b5 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert378 : PLift (PrimeWitness 378) :=
  ⟨testTri_ok 378 2237 36 0x32e5e810dd09c00208f7ec0e25d543e0c7da63e2bbd58433376d7131983e62f461ad4ab1b81f3909c9a36ddd05547f8c0ba4b5579acee581417f54d4e1ef880f7d627dca5ed1620363aa713acba32a647d228d0d518728fede4653ad16bbd719c30dfe86db13d6530a995caeef4f851954487694de0e335693c50f8cd5f0ab03253b4626ca215d09523345402ee97572e744f9194080dd165726607b18079c6d98a939c8208a96a80e32a080d62052d134d9f9cc5b6f955df59afbc4cff4c158d8e27d16fc49079e281e63c52b0d2941f0f3c61658212bf0117307fc5c136d6520bba2c41775973c0d433fa97d127c8207b223c980245952505c54c129057e4821df697363b40c4c6ac2fe2e698aeb6e40bccc63a420e9246577f9d11096c239297f861c2bcbba96ee84b8fa362c26e71eb4016986dd88ecbcde991d03bf046a7d5a66d3134d15a8dcc9597793206f58708f24727de635cb3f9fe1e8e4276ac3310b0ae646c571ce067c6bc3d840931d8a5d5b488f86948669a2de51c525911fda7074b360d145196ddd8bd5e4232e2a99fc489f6ab0b0791954912d03946cabdb5c59cae51b76532323ea7856fa36de53808ca7c38098441241e3aa7b345167b7e9174e87f7c488a320477ccd8a6eae2cbc07774b821a5f93dba6f368c359a79d036e765dbb8354dcd38cb28c3d85e19e1aad69e4fd846e25e994d1a53f63b4bb349495fc4e3d7558fff72ffc82 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert380 : PLift (PrimeWitness 380) :=
  ⟨testTri_ok 380 1051 34 0x1af7254d56ebe9736247b6ff18c88e715bdcd5b59a9b6f3bf5a57e9c8eadf9de62348f2c1c182430f3469f668d863aeb03aeadadb36ceaf239fa2b2dc1d5ceb0e7cc96a9314383d41563871577c4de9536502cb1bf8299343c48dac36dbadf70d3e85a9838c13f98ba02df92a486c7f2565101493c21a434bd68bd99ddc6d699354eee9e56de894db8c5496d75b05af442d344efaee55bfb94bb09d5b40e0a43c6a820941e50a36e4b7eb0617d6b1354ec8dfa3c6183df87182ebb80afac692b3325ce0ba047c12ef04303646dd8c93f3805de48f9e82de2bf800a378a034ea9723479545d1158447bb553aa78136b8e3acc5c1600191f082a8b8e1a64e677611921e0976bd24498317c883abf2d8ebdb2b0bdfb6f844ccea244037e0253800df8ab8a49a219d4b4070b35109496051815296d946f5aca330a690ecf59c93f28f20a0833c2ac087c563591a6cc1485f84429a91cff8630c4b8b6bc901407460ea3e7b1ea15dc068464604d44822288ab351d2174d2268df13132e71a0c22630369147af78ff53c0c8b4e3d7bff956f613aaf0e4281d2f1f48be8b5e39bfa41d33af47098c70fd240a321c4571ca282cbf9903c9cabd24918a1562e7705dee8de89e8bcabbea25815f93a0cd5880c74b526eee013bd89e893a69b279f0e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert381 : PLift (PrimeWitness 381) :=
  ⟨testTri_ok 381 3259 37 0x1eeec0354c0482d56c2150f84a51890eb9a348ad29f4b40930be9d7e2556ff76e95214249c3b540f6fb69a65cdc31d3517b013bb22bed72d268806da8a66d9bfbd61f7b55aba446e10eea22053c95133b87170ef053d94f4501387e0ba451898c4fae584b04f293a6223ca1c9ed55a303948632d8152a3550d8cbc9ac7f44c79b2a6d5268660880f904c22497ef581d2a12470f112e795220ff9a60a52c9b1f0553532a530276308d85728d1a675c744b5e41627b1283c4ed38fce7582a43911990166ed9eb105434b8707bb3382476c978a045cffcc1c688b927d0d9097dc0b44ce5e1266c7c9f69097498a13f7abc67f4eb1971cf7506ce83cf32514f248164e3b50f248bb1a0b999441bed38cff6aa74162af7aed970d3a810ddbafd832f0f27b19f24e97072b17ed0acc66cd644b230088e4267930468655a8bccd03be28868851cc46790a3a0327abd0ca5b7964f23177e96572d68943ef3ce0c3e9e1ccf89189ccb2fef9ef638784e3a52a7c54e4c283726eb801b676e7a6907ac787554d9d9320d418a399a98dc538e919028b86179042a22438ec49a7d769c2adf1f22c21e4ddaf2e6ce29f0643645e1cb8401ec609f39299c063d9d073891c661858906304fdce0b70d181f98bf371f734955edcb3c368ed8738c177c2bf6c2a259514b28ebcf0ac44931e88110b678972fbd0304d9264a2d3bfffcff5b240d12907e1c4bc496d36f423d348ae57068d7904f1df500e6db6b7347d5b875f55900af89bfcbc4900c014d68f777751 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert382 : PLift (PrimeWitness 382) :=
  ⟨testTri_ok 382 3389 37 0x5ac9ba88d2eb9655764463bc1d3dc6b9e20b30f0aaa8cfb9f56f6fc47b33641f1c97180be9989bc0919e4410a0d7be78648c1180761611abf45fe800ac289086a749ad20676c3b380d153e4ac1f37cc2841bee6a9c7d5df4eb5a712717895488250c4546d067b8fa6c66e7788bd022e00fef763ad2ab77318db4cc0cfb8a51e4e14ec6d214f8a124266f25f238a292e06acfc3e16e6ae32108886c89782514200e347c53568b0f6172d751f2cb6852c95ac91a5581136f222e8f986337f00617462b7aeb7ea8d4e2fbb818ddeb0d2108060d63786782c8fbd48da3f29cf4e98ae02c3bd82df2608db91679ac5c4e12d4f7ecf1a4916a2948707dc4360360e74a7b3b45de091f87ce3bb4c5dcbe249e0656159a8e189e22b36852d0461282db99f08cecb5a25f7b8fe058177be6bc673d945e3d8a15bd4e369e058610f29ba1bfcd292aa19798456ea9de628e4152b510594206d2f5c25f77a273b7443288b057e67639005a285b869a662606484a44c386e77a91b11851786005cff69abd86ddff93df6816ba0105ee4422405201db4a4e65b8a9d97538b49584f32840b81b13db542f9902bad26ccd0bb468e29c82d4ee2027c7078532669aec4714db2a459397d07d806ecf3a04c90ff36feaaf4d756add420ff076612026507391220780224ef9aed23dce0ee26528bd582b62894bfa73310fc1455ed51b6443b5b64eb39595f9a0ebca1d23c4209e4db677cea2aac66a80148508f9aa2f85a620451a5992905745b32c2e5a1b45a834e21d195a29 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert384 : PLift (PrimeWitness 384) :=
  ⟨testTri_ok 384 383 31 0x39571f9a18713706fe70a4fbd5acbde03504655fcee18ee27d975cee0a5ad5a1f36fe07429622e4e2dede8384e8e755417f939394832199e8da8cbe9b80909e072f658d7a30198a7fc725bfd6fd5770299becba6bbb43d8d7ad61ed368edc81a0a47b9a742c13353fecf68c5252cc25b6716b6aa295778c30fa9d1fb80e4479afd6766683f42dcce39693d1f83154af2405e886708a9494757dcef93d296dd4c7876f713f74c995faf84ec4302dd346e776bead1b1eb4c9da79d8ef7ef3995aa73a258b38a5568eda76792e308ca281331b1473ae6a44d33a74f66ae6a7ec602e4435743105104017a4855152ad325f62d4301c7c65e3d0217cffd78cfa1927d24a89b9c2e861bea67367d003daac13151a3ec36153c75cb93408e34a7ed8a98f99a4c3398ae78d9f2518838f56ffff324ef13dea9c30a54ff369b56010bec1886c8826881a7bb363e84935d2dc1766cfca7c7610fc37b9ebf6fe43b518c716e457cc706e814f89aca911edba097c427cd05e9f7254d820cb93cd910ab920fb30d40a48c747d6562a18de789d5883fce97d0811269f3920c92e392fa (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert385 : PLift (PrimeWitness 385) :=
  ⟨testTri_ok 385 269 30 0xb586c035975a398586a61b32a976afd8dfe5599f9529d6fdb735458c3c5fd7ef4cf98af283a6bea0d217255547a1fde12f8c76ee173d67768fbd2eceb1211377ef4e99737c399e6cd624cab983e21773690d2a8a954637b52f0ada3c054d473c9f77c7f28746c6afc0ee0ad09eabfb62d97622fecbe06f27bddc87025aa31cda777042bb3ecd3f2f71aaec40aa687245cb5636f84b10f5a77299e5f82a0dde2da90c3346f6dc552ee2c05522007a2ecae375dfe359b2c460fc0ff039eccc021c831edb33da83c11ac91d6562264efb66701e2157b47dc257c593c8ba591cfdb7d63fb9fad207d974e9e95ca176bb1dadab24a3f3fccf00ead93380c22ffaeaa1a73e08a8e1523ce5a22ee4e42be222fa3973a7afafecdf978d8119a22ac01ce504045655b88b58ca762618f207c944cdbb02256f4640764495a04712912e043f6e7b5037f02250ddf229c74bc1815b3ef4ffc95de0bbec3d6c61ddd83cb73df102cbece275299cd8e59c956a79e085627081cbd71bd1ba8ecb426a774e867df39f494ef70 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert386 : PLift (PrimeWitness 386) :=
  ⟨testTri_ok 386 223 29 0x7bca43f9d482b363bd2f88bd4eef591b944f6d50d2487f0ac6ed6aaa78e5be81f51bf531114c671273c4acf6a795c9a4ad7ebb621898870b4fd453a446d48ade7a5910676b22e74656f7effd2a9b460b09ffc5255da1182e711277ca27a1be954d8ad6bde2243b60f4878cc13d50bc92383a9be6a909b6c11e9d7dc804850117dae6cd775038eaf37a40744da7a9e2314bc912152d928690da70b46dc0dbfc95762e0636f2cf2335198a7f38e55f24fa8163df1a6754716a49e48ba96dc3efed889d6d052039667660370f6cc626493c15af0f3a30bd623faabba3d5e4c18a2ab94ef1e27fc160a54f42cfae570a7c5ffa13f662611ca9e68eb0ab6020a71fa0dc19a14d3edd67b0828af2fd9356afdd1ec89944dd7d53f421c49cbea70bfdbe3868330b1ee7c3cd35e7ac96d514d8bc3ba128c5f330b5713f4643069cfe6b03908f8f2e96636915fdc4ea00b8c5f1f75192f7b7fbfbb150afa127e1ab496409b7309a938a074df5de16688cb3af59ac8ba33b8e5c3735bfa (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert387 : PLift (PrimeWitness 387) :=
  ⟨testTri_ok 387 1319 34 0x8964bed9673dc76528106efd8aabca469fcd1c269ae1ef87820d434278f5d3afc88807e72eacc7bf289e56c0be6e9691217d4eef0abd1880b2a6588532d614a776a0caefbd998927a837646fb182ce0663277e7f3416d274988a1be91168cd102f760000dd8025265bb1c2fa10eedd2dc17c08c17bc387963c16a16bddf1b586fcd9a949856de30606c469e24026c151bd0da17f8a57b153d71f5b2c3ccc9e90b51a42583104dff396e18f22edeb1b74e555ad1567f05319b788c48406a7c0461c1c9d58d4dd485e52cf7716c94082079a24bb1354e4bc6887398a4387d6eb526e78977be18a7deeb69791bb81c2d5c8878edb0ac2d4d85d9af3bf5af15f8d450098feda317500045db9f8cac0f24949bb36f7171d6f3171baa0e313268ec6bb78a02e71da91ec8f1c394a298663e9f9e5286332a4f214138bc2d1ff4578845ce510326d40e034f011bf893e3e7b097932b7967a9eebf76b6c8c16664f967690a34cae94cb43fbfa97e59361ee11718ffaab3de32ec30d475e7a4023827991ca65f2b3d1cf2e31ff48745c3c934073766a22635a1a08dc32ab8c45cf0021c456540fd9b40a9b6aa172f2d6c120a1411790306c89975df710e070fd1281e90d27af2d1d10203c59861ba744f097e363f9ce10cec091c917b0c66498ac1683c2af40cd18235c8bc1ee540760e99edd50ada000c672b32 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert388 : PLift (PrimeWitness 388) :=
  ⟨testTri_ok 388 709 33 0x82a4c97d0d5d45d9ee3a67fdfda6d0a33248022ab25b813e659b94f0da204becaa91fefcfbbc974fd216cece16eb005233cb31a50b4cc351af4b3fba828ea82245ff1642c20020021b364aa17c92bc1bc227f81763a3109f76bd758d663f11ab2f5ef0dade14ada7b84c2847d51d01de008f2a2216c02f2c9adcd6b0cdbc65a134259ec5768cbe4a0aade522cb77c2d2b14f6cbc1ce7b91a90671f18528b8a6da5c34dcbcab7057ae4cd82ce797d08ed7a4f61f5514bb831c0408dee711c7a54175d61a9c72be641feddeac488fc38e61560c69654b05ad85d00cbc33cbdb47407f06e7aefedc52739f60e6d6dafbc0a17ba96d6b3be82cb2b719e347e2c5e44a7a641d056c379a81e3a440ad5077132a4eabc396b2a098babf9cbb87755a0a8436c51300eb6701c93d625f1b6448f5e4d145b220ecae505aba709d2133683074ea5e5820b242be825929c72440b471116b9faab00798a59f5c280107504afc21d11969be2b8de0591616fdcee73b6c51321ffc9da48d83c053143d92547ddab2083c437ac47ccb1e821d07be8c276bd4e77f4b70d824c93bdf59280303e286b75138984088df94cf8ae503f2210dfd2346576e4c06eb59e10a5596bab27db5b286e2122e84d55f6b05b2a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert390 : PLift (PrimeWitness 390) :=
  ⟨testTri_ok 390 421 31 0x9db4913bdcf11491a652abf27d1930d66a6f980dd4cab629018c326fb3d3a416a897fb41e0f9a9ee55262bce6645170f779b77af1fb20dc7fac8d7d43591d60b871d1eca397734fc515f4f68ed6906632bf9cfe6c768f751bc90acd79fc7248cd20477dedc2a12b12d90bd0d41b3e93f733096878f80554fd05e4cc2a8e69dba9d8a03022205a6847d2e18cb894c7d61ca2ba3c5a8ed8b03cb5e95156bd950693a03a5dc3aecf3e9c333672362700a585020275c60e634414fd471e7687b354715bd3f45492c65384f65b9b9a9df19f92b733adc7a303d40861de9a94dc0765478f06cc17f7fc4706cfd7ad6df7e183b1617a0b80ae6eabcafb79537c52491154635d2b058c10fd4937fad49b9bdcd0aeaa8099b396ad91dcc610283816086d3ad4d94e50c65d69ef25358faa8992858ce427a5bf6a9f990ee56aed2627a107e93c3bcb39e921b5eb71ccee51dac7dfbf84ff08ab00e6d9af3708b5ef66807da2c55986d4f2af5cb10736061fd5f56adca5b0a5fb505157e6764756f21ec40dc59dc52fb9b9ff00b36ff2a45733a6d952035b15fa424edb52bd4b75155eabc63b44d965ac76b6d5a2b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert391 : PLift (PrimeWitness 391) :=
  ⟨testTri_ok 391 1823 35 0x47a826052bbb08a61258dd9ae549b5dd3d31c3ecfa5e2a263ab509d420ca4caa35827ac33965712372e7eded8459d2b03262d80c438e1eb70054a88a3826d379c6759a1e9769bcb40530817212e5e4b874d2a617544d7cf1a3b4bfc8ed9bad861c49d90f60f1ab9d92e9aef72e7fe8315a939553918af10ff8ac43c1c143ab83e5c4ca84283fcb6ec0ff02a81a1443b15c72c152581a482053d50b7b1a57b68f011053f0386b866c3d9f44287da6e27682a63f97fc230f081199d7ae766b1a3335c9fbb0fa6c68bafbfd88d040c9cefd22f33b3a8cc9c514d4a5fbd0d12e0b0d4f2ef299ef406925e9b17fc363aaa825dae1080fdf2af23c39bbb53560b6e7d877d29a2c95952f48689e79e629068fc93f74a22353b1712c80850e635522fcbc52719b28ce60dddfc77d7aaae559a1ec65348d7cc59eb0c9cd245446fef4b2a9f2564d7bb09c2725cf9e58bd7d654039f31cb1530dd804e2da106d751c4a099ccb1ff7ba1cf0333d26710763c73da6550bc2fb6cc3f75de2bd5a198bfa92aa2528a10294d47630a4e8e8e1c10387fa87163c6b3f14489ba1f6f65f231045c763c9337146dfc3230b25b76740599b57e800165203361e315457dc61f851d264a71f71e7fa5bd83e86c1e6b863189321b063acf8176b72c554cb2a7506e157f53b5ca14b12dd79ea0fa8f384120c6fca5809c24da98110e7c5952010aab11ecca02722baedcf0abc52ce27d81e6c286cd6f53 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert392 : PLift (PrimeWitness 392) :=
  ⟨testTri_ok 392 401 31 0x66faf31caff66cf538d8ead663083666ec83dc1dac5f03ae0c530bc836ccac086f34ea8d8979b0d2502759a7266cdc47a4b12dd543356ebf933133a08129b7b607d599d393f300775fea031f52e128e6ac75237a9bad25576a5a6ba562ba949b7fa3c489dc6ed27ec879126dfa076b748d507faa1383a3420a00ebb956c541902046c283398a52335688875c61cba873f02329ca60a1bd3d5c3417dced8caf3994269aaf66c6e62eda259d2bcf287c1084a2cd17d10ac44e109cb5d55eed0796b4b696766bceecb4ebe8ad15be455feec73d811fbe0b0fbdac38402f442644cc5a76234e4c84af69e4cb9eedbb51f429081539d25def8b2e37c89230ba2009513a934f8c0b050150370273ad15f8a79d442a34e923664e6d633c76c6e13a04a3258b0044eadb36bbcdb0d5b2c1be0e8c827b67bf3d58b87484b4f80e696fda42ff03ba6a1ec08a8234219e814ac3d1c6af13af973116af187d49a3db4cf9c3aafd3432a48928581b03e14d360cef8e20ec306fae448286e79dd2aa4352c26cc32228bed028b527e5e43ae6f240180187c80283bd4cdc98339c581c99e3261d687688730ee84fd19 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert393 : PLift (PrimeWitness 393) :=
  ⟨testTri_ok 393 137 28 0x29704b767d6fab1db83beee4c1886ad3d840aac8b23c0b18ae81b9dbb572d40c259fbea76e1ab39ee2cf3a7a41a3fad4ffecd8ca036898795b92f759273bb2b7ba23a02e7131c3663234e50d34011c2f353abb83fb53890b441cb20be2754afe7acdbc43612df1c7ca62529ed023bc04a2f521a2e1b09063e13c8654c170740af5c06dbc2fc66071a9c84edad0dc40d7cdbaee14a7d99aadbef5b48cea4bcf0a218574cd21a0aba04e6b918c30a3b093a0028727f8f2607f614d7f9c40b9001af2735f5d6dbfac0289a9bb41e61b1fb3bdd9775ff394713eda8e8e4dcd35fe5650b3e92ad995e5ea96f900c3cbdf1b893df4a9f01e70ac559d3e2a930d756acaab4031ddde508fec93260c8506b13b36dc98a88b33b48f34d2bc6d22ae847a9b6cb93223fa4cc1589bb1c974d97d4a860e03c7af21cb09b2a5c68f601e5684bae542db7b6a25d79f0494e2865eb561bfc015da1d004251c0bca3b52ec0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert394 : PLift (PrimeWitness 394) :=
  ⟨testTri_ok 394 5791 39 0x17fe6fe59a6eace1b6e265af24794c35b02b3264a15eabfd4406e103018ee1ef11e33db252eaafa44211f8ec68c7aa89cefae35e737d19a1a323418daf32904fab4f5d3aa5794824e420fcce32fc7e79f148e4cc7bf9d9995130bd83ce9b8f19501440dd7ae5630915ab23129f3530fb623563ca31883ecb72fb020c29b412a7ba462c3a8aca9cb188410f7eb69b2cd8e827fa703342c6fe1a4146fc06273efd5c2d378927d6fdc5a093adf2f283dbf3f9a0035d40a32264b1004dde5fe7713abc402ad820b4fb569a5d1de59988800e6aa7ab015353a16411c8fc00e6683c0563951c695b74222a9baeabb2197ab96fc883887afe1b1bf9a10d2097f43fef353129c12d31d759271bb1f19afc23233951f1194784a4e0ef7b959adb64d03f08c50f1054e103970ff81d3277ec01e2cded7ec24a91b5f99936c0f7c5357d6276b993e9f5939aef28facf2539ad552e06573dbd514801b5e0e9b5fffa82c6fb747dff9a147a8a53b084f22bed44db2efe28c7455933bbbfcd5306716744b733843e23c819dcc916118d903e9e4a2cb111c9df0c15c01458290d2b40df69b14a99fcb6bbd3ceb0b02ea00d689d6cdb1d328e188d37b65ddee4ab09d1d7afa27dadc917c3aa0c3704bda5fc0e746fc5308084200423e7ea2efc46822e95d13eeaf349edde900ed8c96670f2656024dea969a115c810935b7667b83971e8952ab70392407365920bbda0756eb9e5b64636ae3200a1619e4d0a9d96172e47dc0f95cdae2df69afaaf8f5ecdca3a6a861984d358d4b358e5099b2bf5c61569fb24d25761cfd4cb38c69e5615e2dbe6830a2ca5627411f8aa5a61be5f9529f04185eeac0b03c5a053890c47 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert395 : PLift (PrimeWitness 395) :=
  ⟨testTri_ok 395 3167 37 0x1b050844de1bb2a6b9c167d917511f3daade5e9e3eafac91ae31cd86f18e810f993e640a5c03a5a3176e098c05265650714b97eabcd3a7b7a758ab1ea0673c20784ae47590b1161548566cbbe00f89722f0e30d4f0f06f8269fcb76216d55ed9dc257cc087d639ccd56332b12b316641e1e802a8ac5c5dd168cb2774ee1a91250f540b342a9a845ffc34e667c1d1a9e722f48cfa2b8f97f90017ec3e3a6340580f1f868190c28c11e58a61f25008442606ac6e2ba2fec745e6243f63afce661779abd0c5d5a74cf5c390d1b32f180b601552a0debef6f44d6d9ee89f481fdcd0c3ffa2558158ac70541775d1bcdd29667950c0f819c3cb27bdb5760f5795c1816b60d34598fca8960eb03b4ef9af9d22bf393219b8a4ee6030448b826beb8518a5501b8ed8f67f20b0fa720ea9b03feee8ed42270104a2d64b87655a80824c4fc26641cb88ad527b3966596b1bf58186ff6280ad465e0737b509659f29b12bef63f9883707b5bbe82c8d7019b5de259548c6269843a2e2688df94d14422ac1858941c91f7e87ae941b33e6f2b1df9d9de1d345cc34d498c68849bd76cf7fef933c35fbbc70bc22d5f70b418d65bbb027709b27a19f53cb0ce3fd4e1866c03e33b52a508e56038b05cf42e019b12a57f8bb4c8527979f68de581d92daa47e527c78fac452eca96fd55a6b3aadba8cf5042d5ada88f3b633ef44f595809af73019b1e0c01e270ec6e60db329a6ec404008187b71bfbe5b73f871110490a7a847c37d8270c32c9fffbdb5f29e486054311a2a4813bacdcaa7709626fe9ffa7f7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert396 : PLift (PrimeWitness 396) :=
  ⟨testTri_ok 396 5011 38 0x78bd51f3403e99caec59a7d21ae77004a2bf86b358dfec7cdeeecef3dd70b7d9edeea039d34fa5585693064d0eb7028b068538068040f90029b86c81116f63fedb356b2040ed057135fc3585fdb7bc7b59acb977c8e81b82d4e6d42e7a5cdbce54650d714b210bd3c66c0220cdefa213dad01a07a096405744db815980a576fbe0e46163b4fd9b7cd50fb5f16184c0ec96c93fae465f1601284b0c3baf55429ec512d63d6482da816632afe45bc0dc06b0b2a655b16e84593d65021d5ec805c90d3e8b9f4ff72799245a1d159ea9e282704c3afb75d795225a35310fece36d82acf907d7d0b0fb4ca83ae604a4bd9ce804dd5daf09df53f9addb76d8267f05019de37ffacd90cb99dcec25ba5637a17bed820ef6c1c3bdd2685115b09bd50cfd8d6581582a3578f3352e61f4bb21ff2a7a581384f14cf33d1524c9f933ca8caa9f903974ad829f04c368016cb9a9fda3dc7393ad745cb7464401279fd8d6c4efa0ab37e86ad0c822123083c2eff81bee735bea06d0bd4ee4094142b7414b0ec4a12a56d6c89a08afa337116e9585d7ad03f887c436fe5b67036690c353363f5c3138d18190833a8820ec4aed4c57e54bf593902f34626835702649b78a7dab1fd899e621f825f1a3386b2e3ede265c88f9417dee3d007f5b00e7e2513f31e8b9e3c64d82f663d41d3a746c7b518010159811dd6ede40bffe99b4a07dcd77e4d05b8895896b056034eec257b3f076aac6acfd4cca5fdc7f5495c08b997f6a621582b9fbc2a6c973385964a3ca9f0aede61cc68cda7f401fa90b3d33e5db355213b0115517c213c4798676aea2a46da2d16bfb0eea496c2bb757649c673580fe9f7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert398 : PLift (PrimeWitness 398) :=
  ⟨testTri_ok 398 12527 41 0x17ad5bd561a78bb7d23080af95db863bd1a9d740de266737568f0e0d2d1b465c54a278ef2a4f686c4f299045e11809670443634b7ea7de9baec6f1e1ab2b97ee2041194b2e0e9ac4816a1051f5c96846e68d29e3431038e566ba6d88d1dce8d0047a1698b995d4cb3ef444914fbf6bce4bbf05419732d6ba8374fd3f28edb49cd41c12ee9729520e6768efae965b049bee7dd263435b65d5ccfd677459c605e95b5bc2e1afe35182c89e4a5bf6621b31594d0cc97aae5261a655311db996ec6852e248a1207f28cd53e2fc55a320eb69b481ed6df3076dadbd7fd7bc52a073ebe6c1851cfb8b68e55b6cfdeaf3b689170697639d12a3552549af3a9bf3185a1d88bfda98ed83b63d04a3d03596e7a7feb257c5f46e0e5678ae2aebdd67e8f78db82e3e6ee3d83628a04bdcd9fb4bafdb7902cceb8d3401444164115e0eb319bb97166d895a8e8e7e1fbdf799659fbef62915d555d4d8c1cef07914b20524a582f966da23b631d6bd75036b06af02d52eaad23a871c485905d7b3914322a0209d39ab263114cd4e2f0988f37a3d20f57d1208d3f2b02f3d43e5f9926e7ca023051f13ae8c8f3d325517e24834c9a267a261f222a8038adbb278f4196fe124db09758b6f3823fa8ed704d82f15319ac40e965fb3a2a143d1cb54563ab5fc7587d3322ee7b49617cd81b3d27d169d71407cc224d74a7d5a0eb0306a7b2fe075bf8e0bbbdde09a33322fad801961e72f4f5978d84e42c3680525b2265938707e9b1faf194ca96d381323de2b861ca42f1bc8bc35a9649804477633f196d5a64f98e2ec4cf6c3bd129967a07c5be70dce0b37f2de0b1c5c553b19cfa4d2b6d51542d45321b24b57ff66fda21bc4d139569b3bedef631f330f6a57624da14cc0506063826f343cbaffb8fe61d840097c816bef3bd68b0848382a4be1a163773a05f0fab758da7b597 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert399 : PLift (PrimeWitness 399) :=
  ⟨testTri_ok 399 3391 37 0x4a2c9205430ad4826a42882ed9d17fbe359cefb3c8aeba2acea0284a7dbe0a94e5f70a211eefc344821c22ce6258a72789e6aac5b7709a63e10d6b5af2992a196de9ea69199b3bc994c850ae13747b89a03ac78677e51e9364dc777dbb5323277da338a47df08e3aee3e4db46eee09d48d4a2bcf4244214922cb2a34e5990e7e1e1fcf866f254e1c441cfa96d48e155cfb3b2115811145bedd49338e8f1aa659ef543846c215c6f4a0eac99fe1c612f3a976d0f55414e4908c0e839d1ef4e2eebf8c0eeddf0d532c2cee48cfb671ab8e86b841c8df980e633b4fefdfdb30bb69bae56443cdc4b560d8f71c258990e565e92e50dc213fd1e3addf4d2c3fd15be2d7246883c4ac516bedc4df50824e07cd50ff4331abee92d66e7548a695860385c0062f966a46d3341d3632b6cae8eec6292f1337399a80b595661754d68caa5c4cedfbea301bc55d18e95b988917b1285bb205135832a01c596842ca25f1fde66d1fdadd7ef7df8945a17d5604d8c80bb445d247ae906ba2a493f790859d2429b490f2f3054a74fa45c7b61d861011d3866003e70fa9a5b8969eec7717e27c1c2c416b11f42161632b39f08288f45fff8b7eaa136e90e21bb2f53a04e1236252dead266f8d48ba9330cd7bfd91026d3050d8dd54259f377b5e8fc54580d3e1a5df7fce5a9939d6b8c499a6fe13c72a4937d7ba1b891db7f78b0f99430c1a76656a534c3087f58b38c907b7698315b79471e52327d3394ce952e14329933a74a6364b2f26e6da2f5e10caa371498c60560f3a2125f097e27e3b1ab39a16741da3412917c41a7d643a55 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert400 : PLift (PrimeWitness 400) :=
  ⟨testTri_ok 400 1723 35 0x11e9d7e24624eac7cdaf12661b49817a1c9b1d8ed0c22759c3b6213d84c9d6758ba820dc149fb7e3fa4e2818a10676547e28657edf9092dfb3c3894d06dd761081d95c02d34633128bc5260e8d65f2d0fddc8c29d9c0048b8e9d165478067c44b786e763ba4915da39b5c31138279b160b52ee503921c8e9229390c6107efc9d013471a1dd3cb353191350439b9bc21fc030200666074477cdf290e99eb2d8f27f544d4761052c2a9b8245b5eaa3dadfd60e748d3d19a076b1462db3c8a3bf089178ddd27154546832fcfda2ad0a298286977dfed1a2efd4db9cfc2e4ae8aee5b3fd3aeeaba486c475557cd4fcf9a1ea1fc6aea85550a71aa621d2be436409d3ee7667b20d29ab7874be2e0376378b93e41de23bb3d95131bf8185a81412e2208147d0ee5c5b6bbfcccbc8765633ea277f4321e52fc3c98317c3fbba01ae5831c49df2464c11a3d4e59e373c7e0d9d98b9e378446e67124fc89a8ae825a18eeeb698f707428efe1cbaf227446f3f0d02415327f8ef9be3b7c85c297e1e5d0c58e086a8e094f9ea8907089c90ce23eff5fad066a2d254dccd0849b12b76016c66e2edfd609108be59f28d648282b8d86eeea9aa62748af3b1a0ade601f50ff413020b139c70907a07fe4d568adc7c65e0e4e295f3a1f059b7af8ef5f719ecb9254d7155c31057b40dbe717d54640dee54161a26691aa5b48f55465f3ebe57c5486fed92f6be78ca857e41b6256233e4286c347700515ec2c3438a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert402 : PLift (PrimeWitness 402) :=
  ⟨testTri_ok 402 1607 35 0x1645523845b7560972d8959e7ac124f60f75a30cf03a2cb68dbd6bb0d4c537b365593cc0fc0fe69c5c361228091337b76c037aa4adff154cc7bc17a84db650c3668fa35fb127fe35f62607e68360483e1897f66d93cc2b003037d425db01ba3222e7ec2c330c9318aa3e12dffdf555b95f3f15931f8d3aa755ad7e004061dc4627adb9905d1c3d16630b28658512ad28298554a5e5c4424c109253a1e0e99191cbe27b4614764198bd62926ff18f2fc52683b68e9598e3804dbe7bbcb91320fd35a957003a0d8b29efab103e019236c5063de558bca4c9e83747a13c909d66cf37b75d581c650869d992b1b87790a871732146473b586637fd032a0ba24747a5297a74779d6b6d0e559267c547c370af6764dcbbd5d6270f5f4d5a9c8c080cd1331a0895dc5cd283c967ffdad9932b15222c96a5bcccb7abdc33f07d8ccd172245d19ef6c94fe906b778613fa190cfefd2ce30aa85d4c5afeff4ff7d9abaa018ec89abac7c37bc175e9848e11e0845b3978d65abd70d2b4710c61768123d4e5f10460bde6b8496dfd88a93740b4714e33d7e0e8fee427b46589900206de8bbbd30973a20cb3e4190468faa3a473eeab1fcd6f3454c4485a0c423b4979ecfb09003e6a8bb32754f484938c5dd495eb19c89782e28217a270dd864ae40e57340f28ed9043e8ecef759e2e613336c441a79dfb37f769f626d6886fad227bf59c7ff24ef7c90e7700b27c1b5b932f1b3d1b1bf8059a2efbce7c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert403 : PLift (PrimeWitness 403) :=
  ⟨testTri_ok 403 1709 35 0x3c5cabe053e865efedd30fba31e17eeff60cec3c7837b7578028e42136d16f5f8e41de41b574fd3c5cede0d54d54d59bb5093bef228e9529b8c6eb3aa9f9f966404bf877e55ce1f85a122b3a8d0c2ac45877aa26f203d58545351cb7b5c8728a875724b25c619ef395c6a405c0e6e292c78ec2d819a3a8b6e54afd189311aafb77639211be62f1a70928b483fa9bf045313b7c16088090cfda95039b453a6938f388c90e854dc61112a60dda1720d9cac0ea1e440547020d6c078f890925f83736c9bb1db566a233e1e77c1fd504eb205b4109c2feb6a6be91c30218efbf662752f3e0e44908f0335dd95efb67f015ba1d5b996e0112310076c10e0eb32df22f14ef0b6ef594ce7e117b44adab142cab29fe8096dd73c060bd045f981ccb79ab3fc303d5b30347a6a84359f85dd3b609c6bd8dd67d29ca5fe06addc73e96d49eabc0fbe67db48218a209e1612a5ebb236e9e520a7c04dfaec47637cf8c2c59ccc73ea79c0651215eba04fd7d84bdb7b421f33794bbe73d299c1f21a69cb58cad1c9e3a0bdae4b3d8d67bc91046ccc0ca50c4e900ffb7cc1c1eb369a059cffcf8182d1b17c0e747af95a3cc2ade0e02cc00688865ac652996582e91621ed98a1a747455ebffc54b7241edb9de3ade4f5ff6aeb4c90f964cee5d1c64c6f24e2c28890270a67818f12ac321ef92644aea48e131dfc87563f0ef977fd79a7ba8c1ec2af7b86b3680793bb110022a260e0a82e7ba5a55551562c24b2ee8c6be (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert404 : PLift (PrimeWitness 404) :=
  ⟨testTri_ok 404 6551 39 0x20f127431e5184f1ef1343625e81231fe026ae4f58c86c9e32e0ead94ed5a626f2e4848cd646aeb11926c532af5b104e066ae245fb58eaf95420825049d96071428cb73fd6f0d8f692c517cb682dd917adaff61f53038dfd6f33b8029f587511027340b11cbdfd34c1c444643d6afffac2ff39964bf20f235311d7906b48f9b98251379cdc2520722e153285e96cdefb92f0969c2aab21c2048c93314ab302e18a3d62c2fead3200e452532ae5f82b2b84e97669f9182eb8c863f058550ebde456f34f3254dfb426a6fddcfb2d4569a31d886ad4885164745d35e3b7c443629b281c2ac6604330a8e5b00651a7bfbb41f3f8ea6e58f4f3fae5e5c1bc76db3b2a27b0604a589acd1287ea1e30410da7b913861c3e43671f3ab1bf7d502e8ee3f0b5ad56872069dc7c09dac1dd9101b55b4dcfc9754975c01c6e7c8e534ef95c0630fcb6d6ccf0263d58e171ac5f8cd3a98810db8785dbc68233916e393ccb5a89476eb735eb4a13450f1dba7cba2f31315560334555dc5ab20106e8f6b4890602e2b1610fde58c375b2d3d0756ceeae341596c025733d21014e8547d33c30441ba8536c01e0fa5ea548976fb21c7143aa6ae888b944c9bf305d5399bf7a7ca9093809881a0c99a09c681963a69469a34988c4652f7ef6f1ab548fbd5e327e0ce6f5ff0e52dafbda7ee33a95257adbe7ddd87f7b10963c55a3c259220fb2be37f7841d489e860e85c0fb6cef106e171712a82a9fb97b71878b95844c34d22e8e61b1d7c8f69abff9b5448ff60dc309b0c1a2d83765146329d8c9fd1370cc56f22c3bb26714366013f2eb5b1daac8869c973c3388f67f5a6784a7c2459283af146fda2ad89336a8fadda7d2d6e064e3b1a44ef1a5b85e941dc75e8459790e16313d0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert405 : PLift (PrimeWitness 405) :=
  ⟨testTri_ok 405 1427 35 0x6dcb55d5cd64092a351e86479eebc84ffcda8844ba52afffcd933fffce15609a221d3ce8e2c6c1248b9951c041a9884727f4d5b686b6582a10b7e9cecf1f8bce6e9d53572dccd25d2b9d2de048ec549f70234b84f1318b87d041a9797122d4ab3208231e177ed96f1ff0d4c609c8900f6c08f2767094bbbcf58f3b6d1ec5c14e57a84792abe59783498c8c2c0362fd30a77a067338d2475fcd98e9606ef3e86f7aae58dc409855cd943117471196061e1feae42d2a57add55a6fb095b58873d7fc5e79e7780a28bfee2f0da609a6882ef520ff1a83c659b24f3886e7644cc71af3a3487985f4df15bd6c825573dacb168ad76ecb51b2c2dc0b2107a46d2f0cadde85339a5000ddab4c3a3b8ab3b83dce71a61ca057ff2ecc25fcf1d52a0482b31f12e5891fd759d91c9c3a6eab121cfac3ba204b1efb596bbb259611bb4ccd678a0cd1389e4aa46c1a0c2d88cf9680ac61689233d78bc342cbf12e2689e2819393ca5254e99622805c79bcf2fa21b5ff5810e884ae2ede90bf07a1e7040105f6d8d5277a2bd05d8a9dd0e22cc61f2d1b7f716f52ca209f1449106dad905b4889c21d0c9aedef43e6daf54330e0f4a10561b17997feea2f52fce7cc3ec3a55b8c499e328e973371f59482033b75839e6050022f4cfe2615c0f452bc91a392fb3e3f7cd446429b2e7ea15b9ecb60cbd7050db59783826f13138e72acb3cb0d3be63654b67ab4d4d6c9e65bd80336215f144f595 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert406 : PLift (PrimeWitness 406) :=
  ⟨testTri_ok 406 911 33 0x6e442cb5da56d24330fc421b1727a33bfb42f9cd694ae7500637837d9a83f7b761a03fae9eec0122bd5e40999d64ef2223e762f4fb1e51bf2023d96705bfaefbd9425c852f19a7133a58759d47734a49bbfad376d5a706ece49adb6d0c8bc58699a5745c7c166bd5c2b60d011c8856684beb999f0fe523a2f0b37e6f88805c60e19c560a83ba61ba82c27af96ee45ae68981f325e4caf41f4e1284aec2513de1d1095300194b6c90f99842703503a64cf17abca6b9b4f46ab02d0beb3c8cb201a226e6675897692081ef92d4f243c845927b4d8c4e8fff7c065dbd902b24ab30b18b0eaa15527c08977875ad71f06956e3cb6ba262e6570e58998a77967683bbe819556ad2b7c3f030c246b9c3b18456d57e3696182bb61e99aac3a5d086f28b58024973cd79bf73e93e15f602f96ec5f29b6a0d80657e074bb25b6a87ae7e437b442fda166399e76fbec76560daf98fa648be6a6e9496e7e30e55a45d9f88e873472e213d392f829442bd63b8532e62c4064e9eb2c58f9e2303d61b9e9a3c4f8bcac02e64309321532da63b194e6d17dcda09108efeb7a6eded0b1a8f9cdbd3f42311916010a74b94eb06caea8663194ab6b0a739fd3e03b8bfc14131b1c8146c0719ba8a4def2e8ba8f9f00e20591ffda778a367f4d9ec9a9aee8607fed5e48f99aa596dc36c155a0a603d9cd2b29dc33dc2 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert407 : PLift (PrimeWitness 407) :=
  ⟨testTri_ok 407 1531 35 0x46968403454f1fd7f9f9f879f08a6b3688ce6e5376797101401d345bed775b2c58f17863a04a6ef1a8f9e6a532ee14837ac83fdfe99f9a4136065c45c9bee383f181c9426d87a6b38a16cba66b515bbad2557cf3548729c66429dba02f2e1ad31223f1044640c34090e3480187f7c983280c64c90cb8e63c90559d2e02325319181e0f97478d89047cb42bf20000df16dc87f4c6066d91bf21f549ebfce8f4f6d54746df072effd41478e0a9b8736ffaf4b237f8c25875145a1ac3a8fdefdc810f5cebe6660ece06570bb47b48ad71c2c4a5cb1b31930804443118a4484f4cfb90cf67beefe7459e635be97255227b8cfe8fe07dc22cc2e00aeb202849d37bcb11148cbf872c5593d5b2ab2eaae63f356d9f5fda437ebb5f5e6ac7f64ec0f6133dcfcb1b4d2eae4b50acf759460d0ce11dd19bdacbcf40c1c624d96e4652e89f4524180ef183bf8d12605b1c0174c2e3c1325349935bc4bcc82e4c035b6f8d50fbb88fc7b5151ba306cc2f70961c8925fe00acd25ae75a710052bf9e2d9ea35ff349c760c30d4d59990f8251bd9d2f8ca5e1344dd5307e2591db36becd7792d695134ff7c31903cf97ac9fad3a06ca632bde925bad7e0042171dcd5436cff269953f7afde5ad92d02c1574fbc98ad425c11e1cbf8b4a9254ea5ca4ff3b5ac25509e429584692dca97c2ab8380601a36ad89a57e6e3488fb75dd6b2a29a2c3eaf4a97f27ac135b017353eef0a4dda4d309b1872792a172298da0f1 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert408 : PLift (PrimeWitness 408) :=
  ⟨testTri_ok 408 557 32 0x1c6a545458b8cbb159c19b98130133fc10634565385ce35fcbd6863a997e913f8601bc5b44978cdaba0a68f8eae5cf30762d1242bdfd73585a68f0f769734614e0b32c73eeaaef47b982bf811a37a739fff35f5be403e3886a2214c66d8597d451ac665ffcb0455ccad8d3685608bfc7ec910ce0c2f28e221ccde0669dc771abaf30d6bf9ba36fb19f57dc3099d737abdeffe5040ecab29f6bc798d4662e754c6fc1b5dfcfffecf11c8bfd6e6b3f9694c70ce7778f1e277ae66bb9060dea3d7ff0fc6d12c38f9a753db07df31bec87f73221eaaf2d15e64626171eb043ff99df7f6910a7bdc6826d6e03000261748b4c90ca8850ed61f0b0a29370e68f366a2328716863a7035484ba72973fa5212f6b60984ddcd0866348abb3d90eb7e37c043b885d777ce367a195737d0300136982f2362dad939ef31ca8b6a5c2466734ecb46203282cae15e272574680d274403f7ba7ba28b98982793c68a14540db86cba1bedf7bf55e63a41ae19f33111903c019c6a7daacfa548f9b919b9cfbb1c90f47fa06760e31221ddac722282921060feb1a06a2e546e5dba30abf56608aebe5e44069c5fe681d58058af120b1babb8c7d81d6d02332b4f3a56c2be45db5363d1e0fc2af32ab9313d174d69ec949cff8fc5 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert410 : PLift (PrimeWitness 410) :=
  ⟨testTri_ok 410 1523 35 0x433e5dc05f328c02f195c9d9feea0ba82d41e0756ce7e888b3420ef949c2ea398ab19029df3262d5d3004547b7e8644820185eab96877a3f7a16b5ae9727e8ee7dd768ec9718388718feafddc555e347beadadf9b9f629fc15371076b17bd9ce58352732541877f61ba51ec752391e255dc228a5892a531f7090232580d3502fde33a1321f3fc76dabd1675a5d3659ec092981b256f6c1c61b9fa3f01a861b5dc1297489b97bf7e36f5a1a260d242363ad1f26089a6f68154d65bb38962ad2fb7ccb96b3f2dfb2f52192761ed343057c4976a98b60006ef9f9027eb62933922e64b47c1833792e69f9d97ed2c720310f9e44b138f9df728104cd50f799634801c8160538f9574f9ed178dbcf98a59b48567e9a2d9a518ea7eef697fb89fc89ca5ddccba12e07740f472924807bbdebadb030607e516d5c2a52ea369825ac774bf63f1212834328f91356bc6bf3d303f557d211fd5af39303af75e5a1eeda95bde9d636974e70260e9b52ec05017c2e866a4322e74fbce0dc65beaed474f933016a24f0e0a37d315a162a3dfaf9b0e569d22a6b41d4b7941476956631bc74a455aa0c7437e42aaaf65e96a44315a51ada845016fd620aa43fa5313ee7d0de7355b7a3e3f46b7d05afc577fffdaa2290d027293b9dfee7921cfd0acea8009d8cb3e7196cd366b601515f740db7b37392a167fc0f26b20f1fef8b89441911e823ed3d55ac8dc43877310d64b85b14b118e3f091bfa67fab3d183bfd40aa1386 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert411 : PLift (PrimeWitness 411) :=
  ⟨testTri_ok 411 2503 36 0x5a4465ddc05b08d6b8256fe32b5031cef9de3da28bc385e793b0ff230e582b88b673b80cb4ea85feb369cc01bdb78e2b48b14f5c370fed429dd6f29c384b4d58cdd088ee4d80d90f866bec030fe76d33fd082e21c41b9afbe4995b741bf10bfc98ae2bcb70995ece6ede22d453a24ab565d817329da389c9f10280c3dde9c09465d2559437a8fab43d6681fdd92879ebffcc4a0d14e67c83a95aba7cd303fb9248f0bae7cf8573791a461a55b22379c3d1e86606c7348c460cfe2cdf5516f07600b3149cf34ec236c1ae73dbc32646ce91a9f6648a90b2bf6f4f6c343fa1e1ec1dd0071c9e91fd9b1c98ed06b2c6cf88064724b6a879c47229ae858e0b6c2a978b6cc3a09fbf4aabf04b7b51747a178b9c78d20cb63c060b338c9401268a1d03bfa53c3bee02e56bb6f70e36c725fb709f2c063bed01f33b3d0776e5e7125bd2bbc8c04dfd840ed4f060cd6195e43ba5eb8bf54487a3f710067c8655d8b9773a95e638007ee6e7041d9efe6cf8e55b9f6cca8f17c9fe85641807e1ccc2cb6c6c3cb787ca4e661ddeb6e8be326b2b6498ca499fc7a817767b2f5db33dc46e29d9016710aa0619914d1888197e82f3cf58ef91c70644a2516d4786d5f032abeafb947b243f0f2e7882595decfd5072c9ccf1544464004a5fe3a6ec5112aabb90e085d8354b604a13a106c213a10a27bbcf405a7acf0c23871e58530e00acd611e3b6c0bbb32f61628bab41f5bf67c654e589cb30dab2909f08a6df64d64740939b7731dcbeeeff75f5d5dc9bc731149ed6e23ba1bd58f1c485723f50b0efc0b25a9d81d043 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert412 : PLift (PrimeWitness 412) :=
  ⟨testTri_ok 412 4973 38 0x7421797f0f30bda1691d5975213d2b9816976957d996c651f22d628fd1c855fc122a1f0cc447356a8289d7575ec330782f4dbd163359bdefdb3e0ec6458b69bc6c4c9b542e38f277cee6f677ee7a33245102c010adf09e41ab4f5809f69657828423028a347923ce864ed32d777d065d8971684424bb382c67d7542491111e280bf9fbb5344483b447cd51b9f5db6439cce3fbf55fb635166fc36ba48ab8b4a81ba1ee6e3afae2d08e6ce95bb7f186afa40ccaf8bd3207a4e682d87d2f3b4da23cf1e4728397199950c065b41f8086e0ecadecdfbad49f2454b449c026e033789a3d6f39c0d03b56d611dac91dfdf3cd21e4150cf7cea40700269a58e214fb703275cccfe0a9255d646c84a6a423f407f7ef21ab191f08c9eab54de0c21177a48b4f7614f63d2ded02d3c1630c4e9ca4b39ba23648f13ea314463ca634be428b12c1adc74a63ecfebfabf78871f9e13ddbaf2df3f9136470bffb88ec0586b87b68a03ffece689f980a09cd6608f196467f3150caeae57ff4413187f778ea810a051bc4d7d999cea5175d927662eb2cf6228985d0fb42acb3795a3319fbee6be2b99a76bd0ee8ddf5408fcb6fe7a4be52b327aa9689059162969b7dae97866de3bc50afe47819b6f6b61d70188b86e1406f34465e3ae27496d033b2f8056908e8a202ab95d765df1bf49903da3c4b093e60ca976182459de6750fff31e6e59a0ec4ff2fc927fe0d599f1c47bc3d37b32ac241035eb91f6bfe7afabbd73b6d2630220016c98ba88f9d570ae521834201183ff2e05ce0950aaa26c3bcd69ee2a6b254f7b8dce21c59ca1f67411edbf3b046eb7bd77c703808f0fd602dc6a0960a8c9a5bdace92f935257cd502f4a9cb29f3c9c5a2f3320876736 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert413 : PLift (PrimeWitness 413) :=
  ⟨testTri_ok 413 1601 35 0xbd17154b2ad6b29247902f1d74e7d58da16a726dae22bcac922f4a6842111ba64a7cec39a1842414208989edf78430f64f46e428976b07f470314448fc9a004270499f5b567188bc423ff29a8a40ec85b8713a3ad6a202438d1760968799c79fe31f6d3d51a2d2946ddb1ceab81aa7e2a55a972b420afd4e11f542aa53567b8d8ff04b003843a9fa13e216e6a97f9a171411cdc6ef002139a5f8ed3fd8969ab2274fa0e676ba66f7b6cfc0d28139e83d3db7df84adc636b625728c49ab5b92eb9e984ae4d5a6201e4cfff349001ed25c9cbf1ede73348b0a0d266dd7a4676552a19b3b9bebf5c2e8688b0033fae1afee713de99b623e7a5ac7254ae97a4e31596c94c3619ad16708e7f3a1b8f329b95ee73c6c90f70265b3f2ed55b4ebd8f9a16f2d36ef55c7217cc9ad43bbe6ea5760998624b9e8e18532b4d0f0601fd0e3721a25f078b13608c5b77206c921470049a52c497b2d1e86f45fbeb8ebb1b6cde6e087d52e92ba23c097291ff6c45bbe60489c0f7c57b6679f797ee290d0ca760f4a6dcd45fe3bef84b676b05e075a0ebbc39be3553448dca101d61cb43e3734f427ef70fc31067b37abc6d75742c3339706797ae1d49f8586371e63db57317437cf5e0d5e90f3b9f85e8603ba679f7755328595e31d73c8be41fcbe02332c971473aadb08d472385abb002d8192324a52bc9a5aca43c0a713bdd338c8edaf5dd9f621e5bb50aa2e9480d9fa6ef0abae9144bee0d01842e68d22811feeb4f890cb5ded90edcf4 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert414 : PLift (PrimeWitness 414) :=
  ⟨testTri_ok 414 5861 39 0x102cc69d360b6deee77cc20e1bd0b3c806005e0323299fe330fa623bd603f26db95f75030cecb893c66972196df7ae68fddf8e296ce0d10d0470d33ae3046ccb4866ed4f335450ca764dde0adcd1049066bdd14f916ee8ed4f48600f62a40e908e03afca2e181a27010f58230c8066bcf0bea7ba5dceac8871d86f4e9b0a45504f6e1ebc2601cd2ab0beb59e4cd6c723132d7e5a3b013a01a5ed764c4a7ac872a328a3fb3327748d13d3ce2b79b7d0a598726c1ceb2f0019358bb27601e06468721819da685bc4b8589059458117d3327e081a7855d0070874f330864f1a97bc36df013f803d759aba874ce144969d3fe5456311d1a88ca2b064252cf10ce9003f3addcbefcfbb7869024c272582466730757dd3f1b5dd991a6107ace3c4d832bb7a6f4b82f5887209e59f1751085f228492655e0eaa97ac6de42304deef061c8043dbee0d80efa687cd791b13e53d1d9c30b9369cbc08d9dbf5680a2427e49a74c2bbd5fd8e6be669e07ba2bea3874e7ca38fa0a7cb26d8802d16db9493918a7441c866b2b549bb5e205215cadabc8fe36b2f0efe342b7fc376f2648d5820103cb02aef7489dc7462f787a840fb7ac0a638c5b6f8a4e26f93cca702c817d783d8ef31a0ba387a81b107db9003fa8a64a585320dde962578df676472eaf8205a56882c9398f9a01de24788ce1da56f80b3b9a13dc7e632205c40aa78cd059116c79ad531671c1a93dc135f369cb269483791567cbc85e5e8b9bb2b7e694bc09633da644f6a7fda5445aa2e45d097138c0458a6f313e6294bd2494213038f05cd6e6c1a78b5f6370337a6a5ab07704505a08d75bea5248c226390358351ca07c755e5b169057cbaa17355824a5c0c514a8071e554565d5b2d65c5685c5f4defde156bd5c4922eec04 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert415 : PLift (PrimeWitness 415) :=
  ⟨testTri_ok 415 3041 37 0x213cbaddb9ff1d81dbb4df9849df3f914c3669b3349ed470ec83d0d1c16ebc7074974a6ca3282b5844bcc109e55b979de143c5cec8a9fe479777822e34e55f33e773061e5672432b121f50f799fc39530588d5ee03fb6f8dfb75084795f18357ae9e08462b9fa60ff99f26170aa0a19184584817a1f7fed4542dcbf7c98f09af4eb171a7c6c3d627933ceb1dd76823fc634a0ef499b382dc37388b288a97395b1ba7c62f99e62dc9fda7cde85d43603eb2f8c4163c475616fc2a45024971a6ce4c4568448f268c63910accf11d14d4089bf9814404ad168132e0cf9c0137d3822f937bd4aab54aca78cc88b6fdaeffbdcae439b9997832c75a646b9f1b56306081eb4d2e6beb68aa62dafcab6eca843c325c9a5ad74ee5677e877ea839f512033a142c66e0079bf4cf9015b0568197d4af3b5e6ba8688eca656b5ad89fe84286c532becf7d1a7b83da26e4709566d34f0fcf1d824d52afb9086b69d5b4331c35d4bc6f0abc9f19a3d1832e67a8d05fc9381de7f2c1b976c14bf4ac9e2027ae9b070aebaebb99a893deb3a09604aa62dfd18d904ee56938490153b3853fa369c3249fe1028d55b37a88c422bda3f342bf90172c41191b56cc968eb9979e50cb5ee41080d3fb1fe8462165fa11c6f9c8b4017b10aa52efb67c09350a5fe0d518c43cb937bb01a2d069d7dfba87cf95ca1ff6588cdcf704ed9edb5129bfb41663fd98e5fccd54707c2123553915b4c2c27c5a32dee825596eed615035bc82051f375ef941440514f01126f771c2194736bbfa0fad244abaf62e10104d2a733b51c0022b2749a87bc8b8d98f4afd02ec6323a72c00819a4ff46cc (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert416 : PLift (PrimeWitness 416) :=
  ⟨testTri_ok 416 1697 35 0x8b136513d99cad90576127c91b38695fade35718f38a5d8f16b6d10a2ac54b177830fcfe435e0b940b21d212a96cc9f36b21834b7cc509ea663adcfb3852925e92943f6ed261f342ffd2875c3c2522e31878c34d3e80245bf0f3d3d3edf7465a257d1d8d20b5f9f8024500e66aef5bee55b5906c07453ea71ba4e8ae447a82feaec9361a4c9b56035e8a7baac9c58721e0a99c74e836fa9b7f7ffdd92869526e23d6b028fe2d4f39d99427e4749d002de0415dac60f32a9c6333584d280a5b5d9034dbe1de6d3501d1c6f0fc38ce9fbad978973f57c67e5933d7effb7a725e7dc62b6de59f5c1cfb2caa9b00ab3f3db9aa2c1851526f4e28a4827b966a0b78b2728e98a30e38068a782d97438e3aef51349a37e5577b3b8c5b1ef0a9f221f1420381f5514a6b078a6e50d89a7d46178bd0611b6d179d658c3700788bd355ec33bbfd1c2ebb0324508bf80dc4be5928665c32d0ee6401bce45e98cc392fd9550d4e39d5240b74e0d1fdf32aa0b7aa314e6b4afd1099e1a8dd5c829574f8f17b4f1d19dfd90e0779a6f369ce956292f886e7fb4f065a2340affd1cc92be6c6eb41fc606d8ba6351fd5398e6c874053738194f2b3567db3b02068fe47363f69aae0d2fe6021547f85a51dcaf74d2d6a0a36d3a93021892529e6270e6917827be0bfb19156462770050d566065e9a1cd145e4c169da546cb428e1438fd9d78e0568d7c1c0d46b1e18b8b617569ec53d480f55438b17e5fbc1957057ed82d4693bc9af89bea67181eaf1e8f7a39608e29 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert417 : PLift (PrimeWitness 417) :=
  ⟨testTri_ok 417 15541 42 0xd73b74fac98af4063481dda74a14eae1c3259383619fe468bb43e181b9758c63251e13d6cd4ce862eae6532d039bcd6c9bdf1419f78f00255ce3efc9266316d8de6705cadc0cb1e4ceafbcea0f24fb5af4de9639795bea60031744491ab968a2f897156af80ad5193e6b0b02a625e3cee884ff5c45c4b896885d592a2c9ed330e97a147c7bd32f8ad87e1a80746893cf0e930a0a0d86729be5e8898a69da78e144f3c2bd6f7cd38c6b665478b2194a7024a8b0ad2a6863bca7d9e4d4f55bfae51036eb53c6fd138e872d362192fdd2cd8af77ddbe292c0363eafdc8fad76149a2edfcc2555841749be34c107d2e7746bf03ee6f344f7035b87fd33f4c03d9d501cb07663d63a6857c710747b2130f435bb95a94ef6bf123771bf15a3e769a50461ee750f047449f52c63c82982304f94fd10902625d8bca956764001feb074f60e85c71428ff0f5622ca017ff882ae913bd3ab21a5b31d761a7de9f79d633e06fd12dddf605a68e307b45c13b79e5cd35d4594294717ba53a0a486fd20be57e9f695228c001d2430156a016d5c17f3d7409efe1b690d109d060f2387b3719cbef5cfdfce015849e0bc90a6c939790c787f55431530cd051c4e4f2ce1717f3e74c71cdff6e88a214655483c33ea27d02bff6e1efe8cba0e8cd3407678ff54c559245a2546c766ca05999d6a84fd7d20da94a0d72ca7076f2950fab4c2fcbb7e5dd4a1e2ae5a83bdd0ca5287e6d58f0867b34d5d461804142066bfb5dd38dfcac7919b1d9db1c8873cb4a7ed5a84a8663f541af4c608a094d7669dfb9326addb2ca4d03c14a95a4956e0acc0414f5a7359b4c39c748130236a8e2b5a67265a14f034db821105b6799264809c345324199dc5c11274fac55790cc25e7d76bfaf5eeeab99a241ca69ca256b6ab6646694df91fdc1f1746eafb3ff96b794843a6edd03bf180ea5077c6c4d44d89512d98ab597f89ff9e15eadcc7b8532a2e4a5e8807408ba7a4544decaef2400ce22f582f15eda70902a4e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert418 : PLift (PrimeWitness 418) :=
  ⟨testTri_ok 418 3823 38 0x49a41c298f677070e8e325b8706bdd14200ebb196d7d50dfa2c4f9ad6c5ed2b1e7659a7f7d68bf71f73596830f1c1358e4eda9ffae2bb39746efc609fc8bfef79aa9ba386de7a5ce7c7f03359d0537258d9e93cfe5174b835149bab5afa7b3d067382fa3cf3960083e48ee532f4669364af9dc7d000de787d6428f065f73845a0520e8c5001ac87ebc01f69fddcee38a842b1de2ae8846ac27e9f1d3b6063de8d1d771f213baab137c9ff292209bf1644689a0d066c288ff0d4f3876193c9bad3c238e62db83510c3277313a0b81aaca9f3d9e793651a8b449e74417b47090c801c396f6e826a0239c586da09dd04fbfe647337c75e2c8b39b2660c4183f1158f303a24334dfd5b67852d0184ea739a5ca0299a352823e9cf6d34d5e95c8e764631c33148177e185bc16a35a0ee66282ffca72c5396855c60ae2a198b2225624b78bc57c2c602c7ce8a78d5c83383d23081f22d066dbb16297d284b569f5fa72a2410d9cbc8664a8896413a990f10b20fdc3730b544da7edfd752d809a7bdc72880dbbcaac15672bd332cbc0bbce15c57047ec03d7685ae660d32a501e221e6518d7d0003b12522f80e02a881d9fad8a2c93afc44cfce555bfcb0dc9235d9d06b5890dfdede35b4ff2787fc23fdcac454441bae2dde459fd21012736a1c326d73cbf088b3237407f2f8c39a195af5e487f2cddc48552b97c87f7e33b0c20b5d6089ac072ec518b77fd1c66094791a080dcedb279300bcf888980d09b0fb6bdee00fda2db226bc1dea01b792fd402e05f7b607c1171054fb5729510e289f0a352c75f7c5c6bdc58a8c6b1b4509315e6ed577ccce2740566de865501875c306953c5618f84cc3bc018c8838c16d33f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert420 : PLift (PrimeWitness 420) :=
  ⟨testTri_ok 420 2797 37 0x7344b6dbb4c3c57e6a5e98c837315753a00a0fed448f76e75f0751d7c4ce8750038e1ddbd01181ec50a32d1c87d1261ca7db53d496d5432a8484c25524fe6999c18417c784207f3e50381757aecc14ca006b12d9288ea76da85e95b312860528b5aace6a18136e3b16d89f411e4ac7613bde4bffcb9c1251129f252a894fca392d08deba59b9fa68c82c8f02ed8c4d43b26f0f542d78679ccb6f76b6c1126ed76d624e52fbc46c081b74a4a61ab4a08ed9096189c8965a1a0a66f17ae81974b31e1e441fe49e0e0bb0bb8bd31b9d13c4ccdf91dad1fece58bf2271d8d2d532a8d07c2fceccf757ba824b70f21da66a0ba3869b8933ace232130bf7f6607bf70fedc7b3722093319a30c80d4d0a41c9090fa7db7894c0ab7e1ca334de002efbacaacc096c76951a06fb1ea1d0951d046ab4093ef138733157c547c0641e05ccb9fdb723c8ce622a13829ec149b8fd1291816d6d6341bba44c4fe9a9e398dd17367e38282945a3521d610933a36686932b61a58552e476a727c62010090579724a80e74071339c7b6e9e971e18b1eb68f7fa52d074fcde05bf6d2061ef691e80999fdbb63611e1236f3d0f1d9a38ba4f1bc1bb8f1d91c49ed48b6aa4e16537da9d088348ecd336094f84b2169505be1edc1f10330f7f9ea4f855215da8484322d7a89ad0f9dcdec08f42854a59125a1be4974fe4e13521f9dc018d794ce84942c207a8b7eed65b00bc2fb15b23beb7a2e837f6baeb7ee7b965151ff33890fc59a63a89c13215d6886163aca01da13cc6531090d81e135edbb523db0f7a9cb99c4c70077d0773a58414c58b1bfcac6c1784b102f01cd08c34d269 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert422 : PLift (PrimeWitness 422) :=
  ⟨testTri_ok 422 2333 36 0x1848472ee6e108af9408ed3b1c68e8a5853b3c1246689370da345bc28f11d13afdaded29b589339c921455ddb28acb6eb9791ab292453165edebe31d0bfa7cc0ce7529780f31061cc69bc4fff7d82e6f1b6f1f780be935599e2bd476dc526463033ba5cbfa181a93df318e88a5bc1b6df9b59979c80b6506391824f75904013dea4a2e4746d87a1fb9ee59baf36b29bf4348ff9b438d27aba68807f7ba6d0551e786cc5fd49c2a1e591fb41352bede2cf1a8f12d6223cb55656c8862c5f2a2faa4c8e988b53d1c1be9adbf987e06b731258666f39da59c810b6beda12a069e08921b0155574f9642a9d19b8fac5f34c71f51d9afba3e0ae212c907f529410571152d65268ee8cbf0d210b4d963666993fe0a9e915129f1282e730aed8620206133ea3b2fab30c2b0d1750ce4368e847b456136eb36410e7518121620e74b0ee5a30e4d997227902e343890e599c696dbbaf5dce835d57eeeefe7a9b4efda8f3611af48d15aa3cf71e6e575c838a6189066703c3c55878cf45b89f85330603950da9a5f0171c14460e984f9c83d23c80833c2bdeaf40e0bf52d305f4d299ad8f64151259b1b71ac58d29c30d1f81b92a2627cad51c70070e1d06a429caace80dca968f43b81ad469fc0e24b854b0eb34584a0ef2d476352c62758d6a8f503348da8d6fd53beabcc172652dfe6f1464f8b3415a3e8f184affe230b786ed7637ed168d7ec2c8ce030e464518c47d758bcb9da8eb1aa9d4c2a8322893e67163b216338aaef5e1dc0c8a0da6ee6d742040958282ffbe8a81a29f93824fbf2a200b6a0c354930cd23cd2bb1d180bb8b51a1 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert423 : PLift (PrimeWitness 423) :=
  ⟨testTri_ok 423 659 33 0x173fa06ed15f5066a961d57bde7a7041e9118a162e17850d65c0e104ca5a87ea741f3ba8b94fdbed2eedf2305598868dc4e1d6365e6829d01ab39c1e3f62479dc7a4a7485f37618edcb01b6b5f938d15efdcc27493df984f90f1ef97d3efe6aa4f03c39d97c6f79d206cea2d38497575bd0e308ae0ac4a734ddf53080fef6a1aa6dca4980a22b10fd84f87385138f0dabec44597e7385bd6f6e74298a9225b425a99384d80508092a5c7da140c869db7b7fd6b90992618e55df88638008839fba8caa4b772c26db11bdac64c9f6c06acde5688c74800e9f620ea2fc88facc0e8aa73c87bd6486e147dc4e24c7f021cdb0321c9adc8bcc1de1a8edd7ab90016489895fd6e4a92f86bc7d83665a07009f2e86df73f3dbf561aeb4787dafb99fac3396357001f3fc1d942b3969adc57921aedbfcfc0cd079779dd25110a0b42feae063238f0b12f271322703cc21865898bca9802672e1824f43c7dc9adcf63048bc081c1596ff91f2294c3dbaff9d62fcb442b75f7ca303ed9d8c137c09252ad66b030ecfb3e402ea69d6dfe8f9ddd14c62796e25f1b06793d67b5f2523eb4e8ff392151655d1d75017b793ec1170f4c1aa8d873265d551ea857d042de7e48192a4398b74db7dddb414e684665f2707973b02d52e913aed99452cd232324b2fcff24cb0418db2494b4b14859d9dc1f9a7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert424 : PLift (PrimeWitness 424) :=
  ⟨testTri_ok 424 499 32 0xa9e1ff49db61f00d99c0561814c0ddb24c8efe633d6c85f3dbccc02aa90620dd51c4451ffc3e138d015908561b4fb9807a270ebdf33148d7921d46b3abc5e0604bf7bfb8adda2daa2430ccf53e52f2aeb5f57fe3db3e96261281e4eeaab5e3c489418850821d60ac64659a3a161f383817cb19f097295b9e088cff2b7ec36bce9168349cc1510bfe5f3393824f6849bc8c1b2793d8461de6e62ae2301fabd74c4a9790e04edabb24af522b6183eb9963bac93cddb31facc0a0515d695453098b699e662c78a927fa5feea925211ed416fe0987ce06434b852219c6badb27a0834b7d3944619974dcee430e7ad306e8827ca9a08d286570e4815cc147a473c9624d0670cf6528d5e5374d448011ddc315aade55837b583314b70c3d94107a640eea2e5d78e4630b0d8159a536fdf711dc835823f6a2c32b22e6b97df4ef27e386efd16542febdb7d9e50ad1f50a3bc0b7fbf9809d6d03a21f8145780e39b95bd93a5252abf3ed0a1420fb4d0503a9b5bf33c51db71ad198f6df3badaf67078b64b00f27f9afe2b68e594ec0c48d6e5870831f4d783e3a98b5d6534a7388855ad1bea4735a25d988930d27d0ce3cfb32ac0bff3b32a1d1b95d526755035886eb7fc9e869f27905853445f464fa175386830b13061be75a41e2beb640 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert425 : PLift (PrimeWitness 425) :=
  ⟨testTri_ok 425 2417 36 0x27e6a33e8b175f433093476716fe74666eb871a6be8aafc25e8b650d148d35b52970115540debb3f8c66826260485f743793eecc7d9871f48b7194f9160ea2139a81cd1272637d9a2c7a412c308b761a014da75d6ce30361578b9e767d69d29a3bf809856213952ccf1c3554c8fa774cc12a24896715863e641ebc1226fbb29546ac4fff9e005cbf31413c9a65ef6bf97504183f0da7c6cfa30c819648d82afc7336578c11c05e3da8bf7029a1d9bb74eb596860b41b482c2409e39796c4874c90d2c07b0a20f51276521843536dc3ae196f9429ca39acbf5f47d3597410dc66c422234f7462eb9ab3f0773734b4119fb97286fa7e4d1891ff53246e251523910464599673c999a3dff245bdb51fe260bb1a826426bf67baa0357f3a942746e0729c3520479e83234fbb0e9abba509276cd7c070cfb0bdd69970a1245dcbc475dc0cfe5cc1aab5808b1cca13e5014816ccd40be10313bbc2f7cb94c72132d891b457fd687112f34753b2acda079787dd969fcf6ae97c24d7497c5248cdc8baffd7a79c36dec2d032df09e46d640d43492b735c86e6043d16602fe2176dca8e4940fc70b8b9a59e8b178be52f137be20a60bbea0f2d70ef4bf98d8a54b826462c1976064e4a48ce85caa0b3ffe803d4f99c03a6c0723bf4645e5d3d1d96db9596b38b2c2e3b07a1e59a13f0238cf3edbaf71d9c9229596e08827639b052988b28ba105315797068a0eff2cf8b8a9d6f08897270d075842288bc056ce6ea0cdda46298c8c57fa22d2ea23387c6f84b4ab0a3ab972ea51f886ff40cef1d102f74e11051b38a8002b6c2a9594e9045bfe185b5ce0d0a37 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert426 : PLift (PrimeWitness 426) :=
  ⟨testTri_ok 426 3221 37 0xc8f4dc2d020c5a786040800d72dad0d318c118976ffa6b9c3ff51bd917b5d1b50ff2b2fb218fe5ad038cb16d9920cba32c71ef035c88207c81fdd15b02041e6b86992a06c97aff888d1c3e3d9c7be7c6f0b424ff017346f2cd7567e20674be0a2596950a52bf7a893ea3930c9dc59e29c5cc6bd1906d5bcde0c561875ae55f3ead7367a303eaa69372cec757409f42fcd57274ec4d5e77076c58ee9780e89a6bd3037280d26aa0a184bd2be9957e48b2184147b60f9a40c38e7a2d877a91b9a4358b76928274f01b66a695e5d490d1c7c9db25b31d088ec229f72125320d5bf583c6c6dba4d6f66a5c7c3232c634d7326a33ea317dd7e9cab15b84d78c47b571aaadd043f2744f478d733c8a3253a5ab12efeeb56bbc40944d17c9bc3ee3a16856f9bfde5a273f82fd24ea303867aaf170f3de34411f78b5319025787a5e6d8c35dd62b3ddc25bf60e7e251cec86b5cc5efc9d5c6f9d96c371669a129b3238ca3f3ceb92bd0081d842e340187d5dbd8fe051be3a0cd7ee9f1ce49414301ddedcdfbfd369441bd0a9532afc578938534e9fd9721139590de8d4d3c06a065485988366a86c7c55f8b8f945b69237d36450bde7b42f0ba70d3ae12a83e416c2206b2ac4f4f47dced36e5010a35106c270acb5dc5c514a0da4cc279c6753b88a817e148fc6a49d39d5bb3a94c2d71903296d2fb46ea8dbe6693fda9e61a689fa9c4b39af9366e834fa04611438c05c054643ba2fee44dc16df062b8200e7467a3642804ba20767ee6a315c2f696d59b674b637dcb492a11d53d139def2ea9ded82a18b94cba7b9fa33d537a9e0d7a732cc6069df7674a164ac02f8cbbc29a0fd5b09e4affb22b56a960b7e81db427 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert427 : PLift (PrimeWitness 427) :=
  ⟨testTri_ok 427 2333 36 0xfaac15da6d8fe22eb2221015fe7aaeb0c9e5cc67daad068018461e698d50aa524224f63214b0e7e672e18e07be523b57be04cc6aee96d3c367b6db54bc7ebffb709b7760d5287474bc60b3a78f439dac6be7db4c9ba0e90db72ca808398cd5ce6dfd2f6017a97e6ae00d6262df22bea76aa54b8303cdf9144f7bbbcdabc93756bc39de9852dec20550de250f0a24f0547372e62ec06dfefa6f168416aed3f9b0d5b040f3e523e5a461738d69823ee6dd9a21411528873bc888edc6ff7cbc1994f408eb4b402fa27ca182299f138762bbc636d546b9682d61d1ababc153e13fe1f142637d697238c6cb6cfa10a260def3ebcd46c59ac240c0bd00cc14c2ef32e619d840ec8d2addb3124d5560c3e1650db49a4a52145c97830de8f6e7da06d327c6e78f229536cdae8b2d6119253107636f7561ff2985c71da19085075b22f229c65908cdad4eea4ad9c23dc2e7602dc0d0a25d30fc71b4a2f93420e0f58313df89801e0151462201bbc7ae07496ed34445397e42578559696ad4f25704639a726babc910a391f2871393f86c1fcbbbc2ac72bedc89a7c611c3ed8d240a16fe5e970838ba91efc2ec096f68db3b8c7a074033bed579ed6313d8dcf47da6551e6795a2200d0da34fb8d02b9070fe563a8e8aadc4ab1999e6a76d44608b3b52222ae005f43a8b274b09583b430bb18598d376b3adb639a6b149e38c11f3e68753ecaf4e7526b4afaf2a53962d4dda71795834f09deced0af28ac4574b1689fb4a46ffa864d57d815baf892825f5cb4c0e7d3018cfb2f166ebb9b957851d013f1781c5b941edd812893017a01d5b82c9d884d603a690b9 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert428 : PLift (PrimeWitness 428) :=
  ⟨testTri_ok 428 10177 40 0x17c06410329ed3275d4cd52ef2fe35daa80fe889ae2f79d4490454cc8f7440f5bda7a784942eb4c9c1c61df66698718a0061a594d60fa5ad71d1a8a0883fb039b06557cab93c7cc1d09672ae99673f63475e745c3d07f18d50426f9ebe85598abaca80d8afb7ef72c896313c6b8fc3bcde5fc770a6ba6602379421d371f42058b2330f159c999e465bf3697bc5fc1c75c3b5b618e1d01c7af5b6a6dcc0e1f900d5fb75b46f6d9edbbda11a0f87343544e770acd1a453256c379b6ef7ff038a24004da335a351bebb76d86a30e1ee13c653f40a6d4b740feadd2c5848b402ca49bbaa5b5010f00494d89b3f9bca88ca8844a075dd9b00e984c992f5b15a854fbdfbed7a9a9ddb4148f0a8aeb0a20e53d348b86837beaa537cda26abc1b81e36f25778480329aca3cf604f9774d8a35d3abad4d522c474e771b207425824f4615a55dab7ea455f03e860a1f1ff4732271b6836d7c6d04fc8b8289e8aec39848bf6aa7db8b7c6471f04cf507464f7e3ec03bc1cda6362e1ce60e345a70a2c61b99bb7b45497756c06a47c62157fa4e18ef03399276ff5c3e2523c0be28732a6cc96dee0b1d30e2c9b978fda8ac89c029b2b0e9e6f3d2ce5918f2206151c39215725de2fa0b9fda21c244c8e0fc7d6044595defdfd630f79aa21f5fce5a090f10612dbf09f7c7e194a3ba1d2118a2be07826307d0288bba11213c6fde5bf11e1e996e5cb8551855b0e54dbe673157a954dc0e17e38225ff32f7adb279ba64fc59e29b15b6524c125cc3a500e55da602f5abc581ac42328e84c2cda4adfe1702a40c3a375ca367c1d0cc0b9a42aeda08a7c1d2171cbc95bd32efd5440a63d7948c9b5ba94d4a2851273406e9dba373db7ac290d987521e695cfcffd0c3a12de6e2ebc40177bbd687c601f291091dcb9fbb615b2b7443abaa60f243d3f93776406ff8b39c657a358e546bca668106857e832155d008227947486dd0aced27a4262c68d0c7e995c9161ff519 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert429 : PLift (PrimeWitness 429) :=
  ⟨testTri_ok 429 28619 43 0x94093c4b34321da91e90acdd1de38808db067f45a04fe9251732ea99d0ac66525d0b3e990dc43bbf72733ed8a52deadacfed8bfb7630935316bd581ce545af630653d6a0d84a164b85a50eac626afd7627f6c7959b4c6818b563a9eb7db6f253b3f30d1bf8234cd04b0a4f912093a71ac02523768caabe351ee8f440bd0987d4b5cbb47edf53e9485931a3bc4714b6d4c7582dba5959c98123ae96f66b97d52183df17c77cd6f5e99d8d895be1e64825d1aa1b585ec29514e50d9d1d378cb505501bd7ad5f270045eec0e0d3d673ac2eadbbb0ef35523c063373c1285160c80c3725fc395f3edf2e494955966c6aec3c39bc49b44637428b34aaa0712560319cd02ee7a2f5c384fb8c580aa582e4f93cfa972b1eddc4f947465b09dcea31270ec2ad1cb7f1f8f49e23abf03d559f21b43792ec01b762bb4f32ac75a51eb3ad743fb9529cc79d018d59aa5cbf210196687380edd64120abc19e29bda9a53f86c15f45afff8c6cbc32228c6139cc8bb75365d1e1fd92547c4f07a9b93f74a63315d5d2dbfec38a5a9e9a6aa4555e736af7d59c524b732f21c6aa96f95a12f99d43a6193f5d4b05b89683bbf327f1c84042bbd10bd719deb92b30895012af82a1bf159fccce7613833010cee18f074dad861a97100b9b5d60757c7b7a616e1ce099b0b6ada6861b7adf0badd603a8f62f831358d8c9c96a356645b213e8aea02c346d4f6479e6b9dab803cae3c297e3d70d8eeb2005bd0a708ca4dea04c5243ef29083cebe948d393e866e363c7e97e177ae0f8981b18538872a8cd831bed77c29e99d72335d6b97cf7c29f1b3c83534a452f4def9ab91fe8a0f00ac7f15893d5201e01da8a544605effcef18dc1722a5308f09afcb2ef79c5664fc1541967c86e1a207758a11827600de84c9e645fc844901db1f81d19b3eff5467e23b7e7160424c8fa1a2a24a1e1a4ced5b968ddf7da70695b5695794b4d979fe488b0a5222b9f96402d48fceb4dffc656d6dacba23567d93a677eb8c64a7465c7cc8033dde84f7509bc450cb398efcd2ed13bb834d1ecb1d778af7b075c66b364fd879b58975566de9ed71f1d6483d17a82f959a5f4b7dda7684bc9ae2c484f4 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert430 : PLift (PrimeWitness 430) :=
  ⟨testTri_ok 430 43 25 0x15f9e6ec45d5da87eba0237015b61a3c82ddbd8a95233bd4fe850cacb881400fb7dba4ff8647d0877e36e7955931796be4b0a9f15fd47ebb4d0c97747130e58e09dea010e3f6aae1bc6ae2282c9e27bb93fb8d6b3c0e91ec95f8656d4c02ad144a8b82b85e37c1138816b631c062634e02181bef83ac235c44b221d95128cb2ae764efe474b2ce77c711b5ef69f0fb5aca9ac1738ab8e5fdfadc138a62a930b73d35992b25ab088927b0421759575e2ad0e40cac2a415db0785023e1f4bcba1dd7eaa9443f79c863e344a2897168cc736901013552527312d23d7837d1cedf5d3919ef689b00bfb13831380364549da8fee5187c1daab3289024edb7577aa54b9df90bc88dce9d399cededc19e1dc60ddcc4ef7376bdc761652e92a1b8a898519affb84b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert432 : PLift (PrimeWitness 432) :=
  ⟨testTri_ok 432 6397 39 0x32b448eb4558fb1d2ae686a93e60a5c36f2d93948579eb6c6e99d86a5e5b156b3e844ab1de2a4742fc2ce71600da19b4ead63b679885cfcee544ac0b3ddf5824b2323b9f0b532fabd744e902a9c960e22875ae0c72f41219b62902bf765df43ce8149cbd8fce4a4d6d343145c2a99fb599df349e3d9b4d67864698a66994eac7b386757b5b04704e68b9fed551de5bc9ade25ac50117b2384d797f97d8b6b0801d80d1e9e0a0a5bdd9bf6b046cfa921ca6982bfe7bf0a0eda68c1272fbd46f9dbfcacf95d27d7d3640b63637dcb1e543fa9a3acc84b515b1075a2705b4e28b190527aa7aee71a951414570a4f16e1196dafb92e0c4a3ed17b34f08aed4c0ccfd5b63c9cb2f8880fa3777f327af8a6101f3fb029c5bf71e5afe79d4a75704bb196d3cf7cf76e5cab0822a1da917bd391a7f6b893b9ba8f78969ca28ad17d52423af101fcd96cad8151818d9cf8a02641fa6e0072fe9caec256c270fc7f2fb35a219c113947e843e0e485bc69f80bdf96211791a894405cabc3cca51ec5e221dc7448cf20f9f0e9698fc131ab94f8f59bb60bc02dc627d9517c7fac2154db0b2febaf3b6a96c04c02f316469f08dbacb38d419bfbb2e2d534a3e9489ae85ca00e2cf4780316e1e12c3143a966a0c5d1f752bc13dc28b3552258db647cfc88c908587689370bbcb702b3c3094766108b15903b1f96c7b12c730763d1b155b0cc1a34cf2c6c3eea1ce357c5c505f776586d59d5c95dfa6cf076ea33632629ff1af54edcc74fbe515ae9ba0bc8ab20d63595da0d40376e58fd41ac50a86a6c891baa993080734321d1956bc223e6294f18480dd5caa4c9d934461b6bae836996704952dc791c4adc0db4f09e5beee831e51daaf16faf81825a5c7c19ab978a85182fda8f3062d04135c758f67d4d5628cbfb762b2592d823a27a8ef6768cd06ecc2454aea7bb520cfd0a20f388e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert434 : PLift (PrimeWitness 434) :=
  ⟨testTri_ok 434 1297 35 0xfff7a12d7fd8cd02270ec55a60a377efeb1a6bc896599ed1b84771b577f6758d5d46baee63c567a0b3f255138fdb8989be6bb121f74b172bf84790182c8e120e2db4182bfdd525f5e30a4d85111b754ac5dbfdf4307e06374eaa434a73ae623b410d65a090917619e2bc027a6c1c447cf58fa3dfd9bc4ce49335467feafae5d4474a2fbe4afc0639b9779e9b5f0bfaf4fd461f475aca840164ff48e353e70778f54721658ff4cfb44df69916f47f044b801e175e44742c47770754ba074dd30cd44d73f105b32a38af66af3b1c43c29e1555ea5a88d6a165bc31fdc509a5093267c6e3524924895cb9b7f8b3558e6418cf0520a985b99b00016b135ee206ae6f41600b5fdc78162f0fabfce775a437dd75a4a083eec876f207a94b62f5b4cb92a6e1b464449e6344afac4adab1c71c176102b004a6e57442fb321866808d49ef3cd7f350f14cc21d0aa3845656270f30316ba1e1ebeefb756410c970c89fe454442e2c1240bf7e0349573c499119d96c35664f5e04a587fb8e84be29119d3a9f1790645eabb228b120dce31e80044ddb204b2211e603dc1d0e884497c93f3183382f2b383345a1cf0f7a090c77c708956beb5c591fd3a09dc68530107cd4bb09b3e00e32e1845e46b74860118b8fb823c840a85c7e32b0cb189c034036e8aa600ac3339d11a3768c6fa468d394ea83864fcf4275a8e34cc90612ad235ef2351d95c5ed63fe7fd30e92c0cc3014f056fad0738cf0377447c9318a114d6c90eebc8072f934487aa7c27c2c4af7e7a3da3ac (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert435 : PLift (PrimeWitness 435) :=
  ⟨testTri_ok 435 4547 38 0x1e0ec9dd6eafce61bba7bee3dff1b9d0f3a10873a47c4f29111eba405540c8c695c7aa2ec6d1e442fc88a5069794d3ee51c77d151d05a5597f04cb2caebd8c76ddc43369eb833d60839257c28eb2d1b8b6323615cc394fae3916a1fe5f1df2c1219e905e3071def6e673ec8a7d43b4a42da168b23d629dcca9f4206c956c27142458811466c93b9b7d8d30bb509ba05d3a8b576a79bcdf43bbefface595d2a122d720323e9073073bef3e799beda86c5f545d286ad9ea83684370867760f095fb6bc0f4b28ef9d2affb38320b5f4c058ac61868881ba129630ba587299ccf5f0fcbd2f542ac8d7b799d70c9013c3014dddf9b86e854f9be8a4fd64e4b671ca53817cc0e270ee6ed8f9771ddf7349d9c1121d2c56e37f4cb6f9f9b239af3e8065b4958eba9ab5e4bd70f1326c5ba31a1482473b1fd353498646338400af243483956a96989c48b4affd04028750f0caade642fa423c533bb59642190a67b1939138fe046bb905ea5f02d231b22f782a29f7170d9b2c992e8b15aa21ff44b42d189252e2e9b32f47b36629e2cbe92c4a296478647c2b3f8b57745d3fb9c80146fb9df610364f1d5f114beae1d18fd791daf20a6809b8fd383890a19fff8ae536c77dc43783090acba66ece66abef0bc85317e1e9ea34e95cbf11a17bd7489d1e260c43783eede46df9169a991760a4ebba8cd763261bdf0b2ba7f178108b19de2c8a8e7819fc5e8d20e077af1d0ba320a9d35205e2dbe96e2fa11611dec8976d3388f330c5cec64db4185950c02c7d578a5110acff9ec0ee4c1beaed813d09d81d66f844e65acbf3a4ffbbb33a16a880c29a4873ac276e8adce0a23360b42acc9f53ad19df7a98a80f031a92e14c9f322c54832882dcb86e5123a5df80f4ce6b0f0459cf251bd28c895b000f54cfde3e2a080c4fb025 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert436 : PLift (PrimeWitness 436) :=
  ⟨testTri_ok 436 3529 37 0x33fe3e8430e6e1f6ef7ac5c1170639f0cec81bfacc75e297fc731218ee31728ec58dc0b06baa646a04f1b0e124401335d4ba3f312bc504c0d6c977cc88241ab0b6f5fa301ca7294257ccc3f3d69384f8738c2a234f0393317c68619908bee341f11e1f02c94414f9a00828e39cd5db0f734bab66f6ec9645013a362f158f0a87364c05c82f5fde471aa64b99a2fc1afed8a1c3c9ab5a21360c5fe4a3621d524f1bf0d368e103fe7d56d4fdf6095a2112ad529aa503d2dafcbf3993c9b5a5297691d4abe9cea077cb2f45805f3623a003c85ad944c1f2bbd5d9340f0f53c319050ed609239fda7c471fa745dc7e0b37de0908416514a628b8fbef4963c45a225c3a7842c9d9dbee92b262a5a39f073dd75457101827dbd237dd5baf28dabe9ce9d436fa05b89b76b5d7cd35d58383cbe99fd1828040382db90a693510d0240509d0630d9c6c3dd469a9aa93d5eda87dd96e2aecbd811d6c82948d525841eee32f38b20f5f3ad88130710af25b8988916139ae3674b41c8060eb9e76d14824eb1ea0056646100892b48cf55022fe759f0f8f8404729be7e61a2d0ee9243136dd76463ae76edb7cdffc9c4134b253338916cd49104bd0f19926ec0b06d3ce0be6554152d0771c253201bcc1bc08b5fdb83ece6972636f12681f54c209ad22cc7247dfc2e9da28e5cc64562382f96e968dfd04288f073edf6f00cb146a1cd29e17d58d5552f4a0457257db67896c564d196a863bc8c32527b4df34ef39b95471f2e5bcef6bd528c185708a98c2df8ecbb37c3286b6fb7d23debdf1482f9b28fa43ad9fcc273837ef615de2a6247c21bfcc1eba1175c9ac78cfe4c3b2b22079e07184a63345719e5cd1b649f71265ffad901cc5a1f547d2f1b10885f5010129482b109786d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert437 : PLift (PrimeWitness 437) :=
  ⟨testTri_ok 437 8431 40 0x7a9fc10cb3ab78194268b6d9597a3272c112c317507e81ce438ad40c8256c37dd7b55dc766a7fc0dad2b5885b4654620beb16881270d827b79ae00fc1442d0a7cea28ef7a2d781639ebe576f1d8a58b7fbbebc73c12dffe3222cbd361d0d8043e1856da4370b25877c2c03462215eb5c6058e8127e5ea215e2d4cec26dff4be4d6216e14c106a14c5ab07017103f01a78c488b8e0e420cc83363b891b4ae2a77a0c031396869d7b7da61e22e191ddc30c6ee8fad545ce2ffa547fe2458ec1391c5ba8e783cd5cebc68bc54d1caeb70922e63f56b311dd15e563865b70faee4b5a924266162d267ffe7494ea0de7c52a34d34bb694dafbc3b07c3e53b3c51fea760c9474910d5cb81e6b894c8d55e4698f4b6c1ab3b910dd747fc62ccac54f8a53bd32e668eb8b00dee536ab7a260aa692a3ef0435b8d27c67cdd20d9095687c67aaa9db7ef21740071a62e842b2a1af72d1900a5950d25e9ed692a0b6272f0de0e392e048f33ebe7d4f4fc170ddcb8a4a7c6b36290e509a482163aefa9a4df24dfcc0ab5371362d768c36f12d7700d3a6f7e209433844e0851e63c6f9c63469b0186bc7bb31e48a96e8a067360afa3e97cadbaaf46ffab6610b7c8d81e39e15d544da98e9c93cf321ff07b1ea14023cdb01154242b23f9a6a6edee0c8708e10091979f22ea4cbcbb013c3f47aa91cdd2432fee5239808e6fdc66f7d66331bddaf3544e87bbb18fda734975ab8e4dcae61c464bf858b5a76f6e07fe0c59731897166c9761dd71205d85ef9c7d21fea2c7af5ba7c97c93b5e9541902b15ab89a14499f66f2fdacfbd10eabe61733b57c98e1f8303d7690fff7701d7db293707950a8f40904c451b7ab33b709695c95eb8cc5c3ecc61d56e4281796358032bb043e5d493748d377d04a31c87be05a4f810c129da5c89e14df18a68cc5f80e1906b53946323a82b43651c936555b0b53f79ea704297a7ff54070d1c1ee2f3692c1d5721ef896815ac4f65 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert438 : PLift (PrimeWitness 438) :=
  ⟨testTri_ok 438 3181 37 0x8c2733e7c026eee0827e028646d77c9e323f75d0d0614eb8af78882b31c42ca2106fed230dd7da7704496705671ff2d2df61a5ed58250ba63f9eb18f7f958047001ff59ef4cf6a042c9c6a72fd3f5048bd5cf9edf5d6559d3e99b015cb33cb97e59e79932894714dad8c2c99aa75df929731e9d87d8ec990a6f308daea832c903eb801bf7e5b556c39ca4dfef98e8cd534ce8bcdda6fbdfc135b20c8e10f00c747cacc66bb8a9bc4ea5ef54613c022a80841f487e5c19249132e002f1f4c21c0a512bbb4b121426c739a26c1998a5ca946780ca334e150723f22b4a0926b8322caa8d3bf780d3890b55861bbf2e416411624ae3a299890da5b4d03bb769d6edfaab4a0d30623eb10fa1caaed7032d79cc0fbd395a3c3c8835b2b964748f36830a5455ba3d5e6f3a1c9fadd860549ab25dfa4a0d54ebeeca9983842f8a95921c1aa24aa58d6a0bbfb6e68883169499b9e3d51123a4e9289f087939e73fd8a64dbaac6f8661cc9eead78b8ee207a2e8551e77e67821103c666d5c6dd1b180898eca73ed49578a5cb6f090305e63737c0828e0293c7daa68085c370c28de8695bf08da219925e68925166cfa538766865f3a0d1d26bc1916018f97897858f62b69453e56fa0c258126f2a22b72c348fd41d4805c114774f57d5b5c5379f4bfe42337fc48c2876ba6958d332c723d7fcb2c757a1bc4a87e05bd8135c731834da49073c740bc5f8652b177803eb511385e92d668aa3b2113d03a3e7329e3ef4d71a5134dc99e20b9766da5a9626971b8c2d095769a13ec801af9da40442c2a347d51f78f968a73f37f7ee55e00f6965af7cf21cb939a38e25ced94f51cc4a38d3c8aad7f324607ce4cc3103e4f0f6730cc06e02aaad17e9be9c8066cb6c7def (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert440 : PLift (PrimeWitness 440) :=
  ⟨testTri_ok 440 1327 35 0x1a1281b94238c7f05e1f9e6c41cbf42780de1039e4503914b7649bce3fa5e58859b9b8648dee42d87b91f46510f6a33996eaf02aa37cc6b748fb504c72022e94ca6211ae434262daf2c489f7a45964a83785635b80f2875730e675d789b49ca89854653f4eb512fde9c0a58fc85b9350f7be7a44ac8367282098b1333b222a64a2d9cf60b2d5e6c75df80b2d00e169552594bef5953e9eab08a4919d5d648b03118829955c618ba575719c04e0df099cc86424d5ae5f3073cce21623d3482ced75268fd3320e90a4a8212c6728f8804055680585aba502b9a1acb64dfa441099017ad10b13a5c902277252b7af0ab65f43b9893d4413f836edd54a8b1758e9ff149151a4819e8faca3af2cc0300a6ec4ed1d2d6d3183a69e2f553e3c02a511cde9ac5302f096ca1ce701b24e3bc342611d6dc1b933c6ca108a05869c5afa5fb8a3dca96ac2077fd0b7f9b57215940f3aab10018ffcaba4142173326ebe126e0f8683507a336155bad1b29596a8b74508f225796951c522ecccbc309367479ea09dc4fc1020418f2f1b40cb3e196846923f55263cea0a48d66a4cecbfc15aac7c69dc985cd14b810c46496c076590f8eee58f98447ab87236140b71de6d1790afcf9afc9cf26200d7e452a63a2c52982ce491b27e32bbb1456e72e9752197b3bbf09ec00d7af2360ebb5ce1d6beabf95b60fd5dd474787b09035b6b98a8926798f6810f4828797359a2d40efd9be37d545181006996467afae493ca826342f7abc30d21f0470eba288964e7a715505f5e70d2d7d425c28730aa0f9 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert441 : PLift (PrimeWitness 441) :=
  ⟨testTri_ok 441 401 31 0x104684af86e1eb3910b0ace33a622b506448a74b6927952facce978f2fde49a6f12c05321b2f8765bc1cfc40f3ea94e5a8728a2b5e6247a8f92e21c0db2ac7d57dc3b90a90ed044b9faa1bca6d96672158e7052265aecdc840687e2f86c8fdc2d11f2ffcf05340ee534c02805919df7e2410932997c44e6c61de709c68f45bf6f775e5fb40b1504241af21e265d584306aee0869235ebb0f327854b92e04acf32f649f2162339761eb274e5cf44aa89f47354742fb32943024b3d72a5040ac806b37d0f46cb797e95c0482ef69652d750a7306c10d5ef8f79dacad7357bca062b5a691775f46505a3baa275a75487a1dd49682d426ec03a0ce10cbf5bae9cd7964a23a6b56ae55bbc15288aaecc50fce7ba05034879662bfbc5d9e188243fae5e31aedd490f7c057972b5c9bc81d56f2e9e9655b1feaa310f209ca4ccdba94f697593734555d8adad0b2399fb90b1bce1cba5b70d3aa205cb46669c61a3412294384712801bc399c04756fbe237fb3d0b70fbd8ae4b1919d1bcd1fd9723b0b2a1f3a93662fdd982984f8cbf3d4d154babfd60b0ff8cd2660eb7000599c333ef915a4b8da674163dd682d87f961264030684ca6c95f554826216bdec7600c8f7705cb9e5dfc9099688c711b5a00394327e9d526ba9b582dad59c04e55e0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert442 : PLift (PrimeWitness 442) :=
  ⟨testTri_ok 442 733 33 0x692c9e968bd0401d92c7d9c6188925ff18e188cba4cca7a605dc6a10049e0a890889a5cb2106cfac2e48ce1c69b3890e199e4f00527a832119909a62dd99dc3ac7e9496b030943da830a44f84561b8d36015d63ab6b594615f3f8de4d8c88f27d5d3c032b5b98b34ad2c5834a14ce6ddcc211458c77eabd2e0aac864dda06e1c3c7a8a2f7d2a22058a483bb6b034363f85fda7fe4513b3d3dd418bba3fe447949b84cb5b097a8dcc8dfa24bcb85f6effba7715918c4948ae4cd0ac6dc69686893dcb17120ab034660966282c5ce2c15273d000ee530cbfb8c2e0945d1ca15e5c4f7e0bcd23ec06caafef5e364525c13f003567efdf8f8efffb6b40f23a9fe921019d6acdadaa30a890472bf81a4c8998673d70bc5bc71c573553d4c80cf6a516b681212566f091a8c121439a0ca3f0f280b8e22939f09f1d66dd8bf31203d9841a88bb11902f88bd7120b9a5830482a4235fd3439449b5c6bba1d040bf7a2a6b2f7f70d3973d8c5b5b60e86b233f0f968e717a5d59a0da304156ab69f52aca4da4cf91a5995a8b1e6cde001b7613b12e07aee77f009c8287b47d3e21257c071ca753fcd316b1d4e4ac19087f3a70d76fd9de760a399110a10360db0d02c22ca9b412d7a85da78e54274d82723c591e8e0e7e89f5c1e530a0e05a5d8a0a83729afffb0007ec8844f0514f573ee707153fe7b28116f9da8a72d1d66a4cc06874938c5136876578f10c39acb324b825 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert444 : PLift (PrimeWitness 444) :=
  ⟨testTri_ok 444 443 31 0x326398a43e44a30ac4babfcc7ce6adecfa8f1fb0bbf49df22776511eaa74dbe287b22228207f523e4adfa2bb469ebeaec0dfa27e780d79bc6b77d58c0795228cbb0fddd54915993b4ded6a019e0e1840ec12e87fc9e3cdc46a28dc7a5a960ac6d51d51cd350927c1ad919e5212cdee010e2259e009e9f881c7d2839c87c35d11ad7246c8558002608b4c38f10b50bdf65722be623abb30ace6c0be7a9d72f24391aab2409f86d076f241c1a02aa429c92ca4e7e36ad642fbdac94505c9b7c1d4bd23520ebc4eaa7626a63a6b0a1a0d1b4fcd57e390fddbf0f10192f9f0cce49eeca7d8359625f886c36c4269e4d6409c2350fe17f0150599df0e56063de9ded38e31d500c8c302eb578c3b58b8dd3a29ccb4938bc7cac865a931f0d73a37e3d6c008a554228ba6441ddad38b865dffc38d4b8894c9014e8c0753a7d27ca0af72cf0a7bdceaf4ce5bd389401fb1c3b1c3dc108b5ebbc214ecd222d3577ca18d34bf3a5e1900396262a98d2efc71eb166aad718e9a16a71b6286ccc3b89039bfa3ba5b35b2d7a50fa130ddd0cc594fe7f864472b8125e3e93e1e73f90ddfae8d61e3acb1c2bcd08426fa132f42be6f2cf5b6d24c8c82dba68f59ef2db693d07633a396b2d5da657a541977cd22573e0400d74cd94991fa46670026766afcb94238e3064a42cba3f394 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert445 : PLift (PrimeWitness 445) :=
  ⟨testTri_ok 445 1933 36 0xf120be3696d61e770fd79a30463a1ffde1ebeaa2e91859f65df18f0e59dbf6ef9d77c0a4efd6b39225915f95dfe5b67583c0c3412fa4a582e053bb828279232b62e6e7295839c0122dd8ed5c621a9d08a71e40395a3d33441bedbe6f6f176944297b69388fe1394bbc27a1dee13c14e04131f4a760764fad4fda034dd4a4a39bc6e57dfba49ee2e641802f65b7257687eb8f1b4e9f2f115d752df2aaa823dcdd078f05e78e81f0661a6ca06f9ec26b41de866d08371d5c30230f12bc0ff658f6c147b099c52286f26f1049f7024c34202cd9c5b149db32d800cd936462e75a22ba6a28fae62b3367ea8c389acd2cc7942d513d7bcb20851f5d7122709e9ea62833ac1b51a1e872c157e64cab0a78ba6e7df0d07394db3b4e4c1f5cb489df6c65edeacaac96185d37d32b3ba5078026829ac01062166fb99b50793ae0b17eca640c434122c0e054613fce8f071840291b72607a12640fa31aaf188faf418c6af4c484bb8138846388e92435b17d343f878ada98a902fb95ae212239ff8ed58bf1503d5de17f6fa6e10b7b56dffd2594e59e7d1e9a1682d286349dab20221826b1eff29b366a1ef626b51fb83807e35ba45299006e151bf7c6775520ae43d36330a6c8a53253825162c803528f18a981fd9b7aafbff4c0aac6b0b498824c1cb33fb3a5720c69bca8a111097298d2a26b07754e80cec5f4bb90b2e579ca045219e30f8c9920c73c66c73ffe9f205782d338d8b8bb25dc64d8bbdffae74ff3030058c1276b678cf5825fa1687f85ced4e9ba684a2df7b68dd71f9e1780e23a96bf131c5c17925993f34960cba848b54fb9486d82e6760d50ab49ca2327d3a4410c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert446 : PLift (PrimeWitness 446) :=
  ⟨testTri_ok 446 3 17 0x18a35b32ff767a0b44e840c6070f5546811c1edf302ee87aeb94ab56516b541489a92929771b57d009b3f7db3250c113a618c2cd639cf6c1926c86f31f3ed705ed0dbff49f4ce957fd0bb4db55ccb49368ed530aead82ac6 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert447 : PLift (PrimeWitness 447) :=
  ⟨testTri_ok 447 31 24 0x466d0031f221c3c68485af7b739830008223443de2d202b44edc4ff8a7744a9f2a318b9bb464869d0b9ed1f9d54d484f57063b5ea1e23972f299cbd62fba51ee15497ab7049303d41af5b9fa04226de0287d6bc53ab774df8a250bd4ffdbea858dd97338791a49c00e5a268183469eee0cebde9ebb5e2c2eacede9748e00061ea62f544728cbf49f1d4c79040bb7e6f16d4b75118ccd9eba058eab3d41f93f38848c312c9a9304c72202a958993ecea3aa8f12de778f28fb3fa9e5b96d7d52dfb9900c612ea89c9b5c804b6d402b3f46630ad767d9f2794fee4cbfe4d4b20034c187a1171abcc0916e7056730cc54f94487b2be945a8291c53e1a2348510711e13b3d02786e9614b2563703f2562d89ce48f77bafd (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert448 : PLift (PrimeWitness 448) :=
  ⟨testTri_ok 448 1307 35 0x1999a8018615c3403333590901449f071b4e24c3fd775755064a49004d4b27b1b87b0d7a84572924b5bac9f5bf472b847c6af636284536acf919396df50d4698f3a9c35b1db1d8abef793bd12db153cd9284ec8f328275523f8756da3e5e9d7414500dc372d734103e0ab234a3773bc6361f1e9adab2eaeeaea4f6b9c2866fe702da6b6d764fd966efef8bf6bef6afced14db06710ade552fb062848d57b4b8218d7c8d2da6e57ba049da575acce9df9d79bcc4775b62be644e772098facc6dc6be46b20c51f32e64155736e993f2719f8f97ac869c990e07e055fd833a8bab0e4a84d30bfedefcf21b051730c9ac24e608e33163cfbdd562b24d6b9fb916891b317fdc4f03b2df9bb395aad2ab16afd5535b3f6b69ed2c4a9ad3a513120a0affafdcaf966d8add2ae5e29c957b394dddba6602e524e2ce28fc99fa76da7be6c2a3cf437a747caed079afc58c2d7c2974ecfef61e2025eafb89f07c0842fef5092ac0d45a9fa024fc6c27cee1b0b1d6ec0094b86c09267784525005114c9c4cc96b1a8f16d6b40d516b1352bf9e9952252f3e524125a63b94eef80826d3490aadc347e6f27b0abd6a7474ff6507e2baae37ed0ec5054843f6ea397dcd19ecf2cdb0bfd40445812d8d7a7b68adf97f380f5e211a46f4d0e3dc3502216d55af89b394b0586de48e633ecaf7875f9238c75b7de06dbdb3f3b4619df00327b8ef5a26afcc167cde8f35f4e7bf98ddd18e9af14f6816014c187fed1c21a1b904be2e4acee1929f158abc0a15e8cb1e402088c8076bd21445d721d15467bfadcb903308c9f6b6c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert450 : PLift (PrimeWitness 450) :=
  ⟨testTri_ok 450 17 22 0x4b98a999ff3fed3031a78a71b0e4b68e369980440dbffb893da41b003104e0fb5699e5ebaec1ac210ca119d61ab74b966b0f238d8187062de1f08e9d02edcbe72b18576ed2007e64f198206fd2e1bac1d91d26cfb6767343130fe1f031d1e71be7b173688862316c74f237ee6b425a2b382975416bf95d288f4b974ef8106fd307c77a218c9e186a1143311a85b40ce5b802e27e37ef85581ab12bcadc7cf10aae9443e0d612e36466c871f438377674a0047d497171714a0f7bc04e0075cfc9cf7c8cf21dc8fec73d7092b46b39960819930b606291b87e6bbeb5617f1c98bdd78be2de0932 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert451 : PLift (PrimeWitness 451) :=
  ⟨testTri_ok 451 241 30 0x75749bc99eded1b73f3dd43e2a187ae89b51124fa7a4e65f5570a5aaeb70aec48e22032fd6b98ddbb48069c5a6cc6f4e3e15d99da412a3daadcc6c83b0b0a5b22b82e4798019bfdb27ec9024a0e88d1b5ce493c4e89c9cda58b434c10082ed26e78a4b0c134a96551e58094c6458245c083e0f235ac3ebfb3a146f5cfe076c78fdb5ae36f82e76f0c606cdc324bfc6e4e07a392a5093f59c020337e167a4fa4e59140bbe1934b0e7cebb318739a87716b4ba260eacfa7071537768fd65b670fbd924eeac871da74f17d6a79494b3dff0e8883e8974cdce2de99208a104cb755c30b7e7647af71345bc9240f2287de9215b7225195b679a93a949bf38d86cd81464c7dec9315167e8652a6e2fca63f40003defc08b4f4ccee22511fc27e7940b96b0c0eced694331c164c724a77cf06a4de19d79580857e911bf30c12f422cb7097a9cd69b833c35b03dee72824c341e42454abe6d2c70726e76d1ebc93a684f1dde72103f45f6b624c417bb32c8ec024a081066d685a88e1b28fc703a0f799ba5ff4e02c01f4e6b440aa37fab4753339d77c7fb3b54442d5bb96e3de3ab82df1b7ba1fb6d0dc284ce7c54a1ff7f515f1ff1c3c7f9db52f2393709d4fb1ba (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert452 : PLift (PrimeWitness 452) :=
  ⟨testTri_ok 452 719 33 0x73fab248a0bc044bfc460b3b08bb775301cfb58fd77f1b681d0dac53d5d4089084d900d1a9de7952195da07471e657ebbc359532d5ee24f58b3bae29383bc71d5d1481dd4caa29369e40e5c9fa77de8284928de6bff6746a0cca6deb3881426836c93ae57b8ba56262a87b8924168dc7d1733d49146d6630218f6898432bb8a86b4f169894fd2fc6e4bd97e631ae2f2d3112361eb1778204bc85c80860b04aca76de4f599e7eeb5c50b93d3ee2117f4d38798ce06de06f310b8a96434b0a3d27dcfd3aa4539bca1091310f96a0021ce18dbe01b81dbdbeafef419bbf34dbb8ce56a3e99859f3689cf9aca44339aaee882011273a0b6549c85a33d8d3fbf9897d3c64723aa2da4771393e56ac52201a19ed4318a5b7670d4ca5d94811da754c961d835c110fce9cf6389f4f3f9baefc8128722af81b551dc5b9ba3265f0b00ca51a9167d455d0e16bfb2776ca479d2573d0ca4abb3f44d4c205e67f3ad8ea41eb9a8b017b1db167e191388dd59be27b013cffc011fc9d4d9ab40c29429bffc42d320913212337ef1199962b59e5c300a0c6da284df97ef6978d465337484b3db7381ad00a11a05ce49c5c37320715f5893c8d90aa522d608c0107661b08b94e522883e36f2a1b7c17088a4ea91b95ddef03974707bafc14b607ac8b3cd02d4005a851574bc5293e38bf0b552db76ffe1d3756f139fac3267b41ba9c26fedc1a2332097915442981141949e93e97b3f9dcfeaa8e38ba711db6 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert453 : PLift (PrimeWitness 453) :=
  ⟨testTri_ok 453 10889 41 0x4a1de3b66387a3dfdb156e77891af4ad686628c29753865cee16dfdb44ed5e7f4b6e2c17e693193bf8af81339b1168512fafceba8f57acba4623d11d671aee95917506939f91e24bd2cc432b4c65aad0049d7484d794d4758955bf51e4dc0ff4af586e075ecfb4bb5f5251b4e998f7167ef606befd885041e7298a92be89f9bf08946af982f5f3c7183af36b22a7608eb19ebe76228f3bafaabac5e989e6f1971feb26da59a433967bd02c2e47d777b3329f181dcdc63b773e57691ee97d1de4c8b8e1b581c8db766d2794f42fc160e752c085751b39a1832064a69b2c700ac0cf59fb83e8e42ae9d9f501f364225208ce53f2675c560d3411a981c2a8f72975c7823ea46e002cc8e3c743d793883e317a410ea9a4159c0a59106824a209fb83fd25599f739261df84d381e03bbfe77bd060afdc04620ffbd5bbfb4832a15391b405b6973bdacf938b95341997382296bb9d08787a5966f2127eccc73bd2d4832c45effe3de3ad649fc3426f5502d65e2901d3a0a3c23456c42ff72770ad49e60d762ebd72c4a6a69d93724bd16bd687535a9afcaf702590b6908d7df3e8c8a3703986205f8f20ea989b5b8c321391863dc2749b6a25192380bd1541aa6d0a79438b19e28e37b463900199cfc97d67182282ca57cf8a29430aeea77602a2817710053e168c3fea9f023e6b9540d590c8cdba371c4b7ede74b493310f2e2a6dfd4ae685bd4ca50d88eb1105b5db514364ff2b92bc7609313bae77ce57055a70707e3f8371e0de9f6473950ad8c706199513e2a30398bbb072e3cfa6340e771b9a3a353023f691dfc2cafeb9b9e3be21c10696cf530d5e1f11db9918b691a10b85b76dc8bc17d023dc4a130e197c590cdfac847eda28b9c42c9ca0f7fd4440a890a76e859c4eb63b75c1a54aaeeface5fc9ef5d48323146b7e1796c647c8def0090ce042671adf9f81b0148f207339ab25ac94b03a8789cd7c1c1287faf33a0cd02527e255293de0b689298815e59f9395c5c37a52e2566c54423ecd113d5902a354bad3380c4347e97cba9d69a9b3e36646602f7a2f6db42 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert454 : PLift (PrimeWitness 454) :=
  ⟨testTri_ok 454 157 29 0xb28426ac9cddfdb571dd7233190d1d46aef9c11bc5a15defe56adce62f132a325074fc12446c4546244db67852eeef5bbf1f05fce97a7473ee1f226661b1cfee3a500fea6f6035fa29eacaf11122fdb359166e6fe08900c21baacb988eb924ab8c55bcccf702f484d16dd4838e49a885d90b39167ae569e3784a753f7fa7d4eab8f6aadcf6d4d8657da2fd4c9c2b475dada215b8dc34e407cc17d665bc63dc4a9362a600dba050b101695f4e39ac923ba71445d491f84aefe3e7d422229a8359b99bfe3c7a4651d9aa4b91dcb8f5136ed48e62dc6de56b239237135beb11ec1fecd40ad8889c5ba71a074977a01ee0ce72679d4cf431f4c5dd9faa3b75e20b2bc4433c85d5b36e0cb0ab535d86a5d72155714a57be4feef9454c03a95ee9244ad28519618f894b1324110b24e00ef6eb12272ee7f7ef51a68c9d5d461b7f4450aec1504e923afd28a1e783b31f6f2c0259de8a6940eae3be92d1a962d0c84cdd9974a2be37297f276852b278dfa7ef8ac0a723f4b86581e4615ba7c75e38f6b42ff4f61912238f9ca2f6131b1df0aa79cd95b19b5a3b924df56079cbf5fb (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert455 : PLift (PrimeWitness 455) :=
  ⟨testTri_ok 455 2437 36 0x8e08d27cc5951a7e5fa62a031282724c366b34d23175d6a8203454d177d9a5174fd485d7adf55d82de346150ea26be786a1ccff5fb3508163405fb5738d368915dca388d1b04265ca446e4745c9b01119cecb728853693f059a8e7d095ab6d7520fc0abd6fc18d28e143f0d768abcc2304759646e055eea5c1854fc1858dd3d5ec2445d4f41c5922e0f8d1701b1b14d40aa4f48c05aae501df62f3f53e2cd8027b361fa88c60425a7e7b92f78ff91abfcd901c2dac03036ce83107861cfebdf37b9397a99534c0e586c0963c1c3d24390fa295bfcd1d503bfc0a81809ab047cf77b5bb07acb48a324040fe5e68df54fb2620fc1d17f673dc8bc36253aeec9c8ee59bbbef72f9965eceef86ea27972ae9977305ce0a2ae3a04f5ed3a70f634e69b55afb9e1fac05e57661e2fd1356eb167cf15470b015f1e90710fdad121fcfe5221c9911cde99ab50ed681fab8a33bdcde80ebcac1e9cd969ec8ddb51a7d304419ab39949044fe73f7a7685222de30ca931615fee9fee0c6a1a730dde5f16244b064da9c7697d2884727f22ae9b61410a85d96d02c29b5c32a78b2135ffd338c203373ed7cf5159483feb9465107f1de409dfbfed90c7e3a9c288d50a978fd7d736e74705e9567d479be69956cc28091406456898cfc8abe3dff81d774a6a0cef67e5f2d7cfc860d1450c7df0c0066c1eacbdef69e095b4132ca53b469c81c787dbee96b5b58a2e3cfaea16a06900fd8d93f7412d925285d8b59e10e89b20bef486decbc78f5ebec68e9d8adc7d208073411fba95f5633116d6ce3f69ed15803726c873d4ef127c6af5749fef5591c2b9c6a7ea4a644f3def0c7369cfa43250036eeb0d10d27dd913e56787707617a690dcf9c540f12f90879ca542d0d21272b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert456 : PLift (PrimeWitness 456) :=
  ⟨testTri_ok 456 229 30 0x51f839bb699898aa190dc7543cb4f95c9eb2f6cd04b0bd596742b16597246e29491771b81b9c3b08705e983660bba2166716dd33a79cffbe03d70a98c7cb92c7b8b8d609351394bbbd634ff95529cdac05e176a71c6e3558e649f2c9c33b77b95e02278f4cae10a67fab5b63f4e4b7fee5ff5578764d6b7e847ccad366699033f034ff426cc49d14b0bd0ed91efa93bc29f688643fe62e18dee3ae8d0f7e9d25eb2a7f23ef0ba02b7dabef3c7fecb1bf4ee02108a18cb7083d639eb296ea7324d07a3e9dc6843dba570d02abbb77919af96f69f2309b8eeb794b31a5b7c399e9aa0272cb2b321e88b933cb2b6b7c7dd324f3cefb84a24f5ef92a24669d584b31d990d31534802bdd6d5a9569250c0c40ab9612b9374726167e5e90a402fdfb3227a8ce602ae8c3efe42d55650c23a09ceb379da433db8148cb1803d24fdd1817645fc0871e7ec3360856dbed506675d0fd496fbaa5a1df37db68bd6635ef514030711787a3b5af903be740ca4724d14db1f32d096f217c26355549574893027a38340487bdad8af9199125f2f14719957321ae23e084f37fec48f0f3aa88b6852cf1d1ff8d38b6e775be6c449108df528b79e8092bf5ec24d804f535b3a23c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert458 : PLift (PrimeWitness 458) :=
  ⟨testTri_ok 458 1607 35 0x2e6bc01836afd4a349c6860021afcb8c0210452c75b6fe48af3a2d8005954693b89dcf8f6ead610e42bb9c3f7b75b0b2fe2b478975ae64cf35f4df23cd6f9d7182b186b5fe3b68269d0831c0c39b335a3ac4e8b8044264bcb90ab1d968f087b31b42a172cff479c5cd0350086daebfd40f6ccf7d0da24f0daf164adcf4b3df9cb8dfdbb4e5c41436b94fe1fee7f92df2241846fd694f20d80a4fcbdb4cfcde2568030fffee32ddb3f89b239d43fd3deff215d99ac2cb140dc9d0c36f03ae83ecb2874ec9d9961c51fe0a3ffaabdeab775369433793d50bbc7d661c55ffa10d5453b93532001a0b00d36f69903c85eb709208d40d1453f472567a72e5d7fd78c9f668ab3472ad0e8be27922013aed5aa746fee39aa7d2094a2fb211b7c15e6b9d3c2e47b2aec2ca4565b09d7c27aaa74ef236b35f7521eb49ea9a69f78546bdf09790167285a5a06b8dedd194880d028ebf3c20c5efa2d0a2083217b4055bd88e98c7bdf75f2eb881764b06a6806d1473038471dd0a19987e167d45b08e3ef9748f18542fa20e014d6e4aaaaae63fc2596efc88f13d99eb701def759a01aae94db21d21948f5fe68591be17dbcf6fb762119121e041754c986610d56e80262efea7aef3052c8a96c91f5c0234b3f4ffda528c78df8a02c6c7f0c28dd307c0227e920c0d025a7d2dec52e33bc68d787c43f9fdc9a366a01685418bd52b854bf02e182aff47256b530ffa28c6a3c3a881dbbca315ad4883b884bd3e6a5f9350eb83f2c8cae0831216637890cdb7a17be593a0a62707916e79f08614afe304571a546851fb9ac119f24cf4182a8a8f3c00d83941b406b693f52779c22c4e05cf95ca6f8a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert459 : PLift (PrimeWitness 459) :=
  ⟨testTri_ok 459 1063 34 0x5c31a61999e2b18a611031800df61de4090b164d2724f604696537b19e9f79891851eb8783d85baa93e6c53c0fe2af2dd341562df0013ce33e8f9b77a17878a2c0e4bde46aa3f5fc48a245298f52d88541702906b65ed5e2ce726d71f02f01a055c9465271c11f6f4e65b25ed509a4581b467601cd4d95427d91c8270adad139d5c7d9b106fc32eb5dd4418747bf223f0df03528b47c9f78876c02eae8ed6fcfe8c726b981ad03ac3a8fe5ffc5379bd4fed922e5e9cdd9a15a8f816109b4dd8ff9262c6111af75fc1fe2606405fa1a4ebd874b1ab27776d9ff52bc3cc05e76259a921434f0d5b290b70323e42b7d9579a346f1ed7adad04d5e7921036e5c4aab8a993f363ab8b4eec6c27c4bc841688d6bc0ef424fd6b1876dd000decd754bc6aaee08b27aacc59a13eddad7c0b5caa3506ad71e6f16e3c330d21a59abbe6bf1fc393941ed5651e9935c3eaded7c0f360ee85897541a54bd9291700a7629fb1cb586d817d07776f53a6702e1790349e790287ae38ef8e33867006c56f261075aa75464a28b57eab7bde5fb4f8b4be706abf4ac784459f3cd75de646d12dce26d988da50a10d8c555b627838200925538dd55618d9ebaeef439ba42854a24fd8b90fd47aef569fb82f30dd70b4ebc5e683092c4f724fabd9b2cb6531c6f196f80c0c330688464cd11cc2b2e02e5bdc62df1598678fd6fdae889b118b08b60f3552da3e75d546d7a3870beaf9d240f9729039fecab1070fc8d85ce62ec76045c6a8baea5ab6fb136873e248f7543d9d31ac3d813c77ffe0e1efbb73aa4a96506a43a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert460 : PLift (PrimeWitness 460) :=
  ⟨testTri_ok 460 101 27 0x312f2ac49cae7ff6b620e56839429889ac9115ec94fba775e156095d6b0458d2ffc174224547eb7fc8da4c3877cf0ebb084d0d65a2d8d2dd436478158953842eb94c0ea0cb5f7d24b1a36fbdb8c85632f339604d40a439325773cb19f1147e1de608891908190c57a5ba4285c73c4e4125420f326bcca59677e8dbd90bc862e0db47ff9ae11de61db1ab65360c541b27ca774dc2ac1c9cd3771132a8c849951b14a5940585b4aeed83b548163017110f67c56da4002d470e3204c4074a4420801fff8e923556b690b4efc7f6084bf18ea23569bfd4d702070b4162329c5162fdef62af98cabfeb8c31baa8e779b02f2bd5f28cb72aca0faacd354936bc19021dfd2ba93fbd1afb3a6db2c25e9a3df180763d854cec74aea91198c7398142e3618f425811e9c074bd9a3ae32e23e1ef9ff11ae3efa3c33184755632c132f9e59847af3fe2e7097f688f96e757598496c2f39debeb645c61662a3d4a9c9bc0ba18bf013d13ec1f1ac43cded24c172902ca9e140e67996ce0d260614d0eb8c848 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert462 : PLift (PrimeWitness 462) :=
  ⟨testTri_ok 462 7229 40 0x24d2774350430bfa2f4c827e714a835fd9d9c3f608a5b6ecd115843fabbe512a80dbdf4e98450ea308309caed0c994f87da2e7897231e7bc8d17a2bd3bc8278ec26a4a943986ff6ee55919912df0c15e48c414f96e812bdf34d6a1d65eec0925c189fc77b775aa45f64598a5b19dc6e0edb79c4830039372511b2c03ecc0a481175350d02ab5051c905898acbe6bdd26cd43831522879c2213da6c8638cb544dd03466fa3032162b5890ba1dfa6f304505a6b501f82bb3698ef5d33acfb6f000ddd8112cf1d1809c9a90d554f93ce3a4000842498defcc44eb18db29028449e79eaafb8637e657fecf43d41140f28ee5bdde1faa513cea42d9c306bd68a681ea8da1ffb2f5790811ac861db3d1e6222e7c02b50fb96a7b58ea6c35a43a67c957ad8ab3cd8fdcdef184948041329c69f49fc5059059d9b9ac86dfaf4e99f3141e109cc9888513ca992ff0fa59e6b91083fb15d6e21f8f1ed39cf910afd1782dad1a1cbc46361bb9f546a1511b55c55025633b1a4ed7708cabb6da82411121a5b32190ba66381f462a852a7a6311d36fd667ce9c6a27f2dc10662f3acbbed4aed3b06961786684b010bb3650fe9a693fc5167f47762aa8bd516da3786121aa76d9df4fd2acecbcec591b0aecbbe7343c8b16dfcdab5c1a3c12406b49770fad0b515ce5e25d77e92304def3aa172971d03fb702b83d99dfb5b9f1ea29a9e7ca1223a61153506c5d613217b9f8014b6411fc80ac428b1e4805d17d7235103858437fdfd82ffdee3982e38c9553e91b1462c818f02ffe024cd51f75e6231b7b09f6c5d64ba002e5100cbf1867dd7d5316717b5884c58233b4589295cfae175a02aa9fd08f5e47c788ef188284e4fa0dd6b1b856b772a5144e1be1b66ff5f75db39738fdd2f5b7452def964325537d22cbedaa409da914d3c9ff2cd9b9f80ca4c687561e00362ee64a2cfcbf1c7e334a26ffc15f6a11ac534da93ad9aaf3448bf43f43676fbb70ee7b662396afa60c8c6935fe24097de89a30a1388bd5d13d3fff45c9a1c3b1f73 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert464 : PLift (PrimeWitness 464) :=
  ⟨testTri_ok 464 463 32 0xcb8d81e9dfb00bcd8a68ef3062f2f64aafe131f429536132001188a9c4bc2d36e571d201a838c8b8c23d0144dd69ca32051b133ea29982555be1bc9786b804a17cb5a34231440dc88b45708e4db02d99ad2ddd71616e1898c44601a0b559e24f6f0161f31d51daa891ac587ab3a3eac28fc5bcabbd21ac04ba6692072c1b007f8ba20f81068242afc256bdfac60f924a203744d56e0208b4242673c6de5bf15f41719508ed483dd4139549085dd81888260dc8400cce6e608c0240c5416c7050068f95258a14491766748c93ce84fd88a14369aba551d2a1ddd4f7d21043e2c5dd0545e652b0f1ef9ee22e516e1531509af8cad7b43048b9166c9b594cc05d809ea4ec82f0969d5fbfa3127bbcf852158fb0d483d604dc28a09406e2a4695b4bf98d6ee3945a11502643aaa223c76bf4e8d16733c1d3358ee9c1f414e6e87941d3ebad89e49cfbb7f8b2838f73c13ba9ea264b0501c4751258496454651a599d6e33d07461a57aa74517d67957ff9a1f2105c3faa946c2fb186e80103dd6e64b7b18e9a3cd87a97d67d0c128929665b49adc1bb685288fdfd6d40f87897a80d788219b1a276ed8c68f56abf40ca852269c636869c384bfb44862a5dd24971152fa8f6144066eb6e64e35f5d51fcd4ee37a4cd128a2ecc89fc4f6172f6034da2e9222527367c38fe44e4261a85ac498be59332a50850f412701992ee68fb65309fcc (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert465 : PLift (PrimeWitness 465) :=
  ⟨testTri_ok 465 1213 34 0xb2dc7a123761b180d5e0d630b8e93b5279d3b249706b11023d0c37187532255953b9d02f04c3dc7cff397c66968836bd984b57b7080ac20fb83b56c5d4a45c0789d487d4ecd68b49d6b096ed9bca9e171584c37c143d64739a9a85e401a99df71e7581da4bf56c5dfeda8c9f297761aca340807f36d254eaeb4edbd778a9b5e5bec173d26498eecb22583ea41af40b96093732b4cc995925382a411b21dd253475d9a04ca64e95b6f355466b59dd5c1c116a46d01f6befd12128cf96ad494225894d37763e80a64f78493098ac3622fc0f62fa84f2838ad219afc1d814fab791e1d071a2c73578910b431d47f5f6a5a437235312d8f1ddf3b4c54989ec57f42a99ef6b2981d05073174c17e55e07d2fb9b2d17c3c1cd8d1de949f6220c9f388a6e6458212d64dfc14d2f50f88d4dea410d877cb5ea2b7d61df04a7be3a0fa7da50e70dc1550e6263dab20b568c9d1154cc6a4fe2f6da9329861a1c951f7904591fb4d40f06607f3605d89725472114807334baee3453d01f04a334d1d6851a5900219cc07abff3827109d6df4221ed7e892f7a496f04948536b7d37a745c125807c9b88e22fb94fe01b5b09ec41cd0f9f35dd3a9f24faceb4629085a3ffd8ecc109297057f279bc44c8db50c9cf74b267dc1706f3c6e66bfe0dd9dcfd8e508262647e1617eb161d496b78b32cb2b451a79c29ab8110429285f7aa6e37c00c8334d16b4fda82817b33fe15568b6d831ed174ccb3dc9738f21c2eaabd6f26844b0a2a684e292e5bb770a5288c0e88426a10e4f5e8591f72eba1862d0fc9ff81cd7ec0c4ad0370a40101b836b34e13dc7d93c61422 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert466 : PLift (PrimeWitness 466) :=
  ⟨testTri_ok 466 2539 37 0x24bdde4d7dea74dcbedbe771d4bfb6e0134a2739e3d70f869ba20f487b91e7d059058377d10a2e238721a795ef55b9976f34b8b18fa0886734846b87f0ecc778be055dddac6fbdf1cde215b7c9ba22a943911184c42bacac22b3beb65fbc57a70ff4ae368ce9371f8196cf2bef56e525887c3d6b1b783e6a3dd2878424f7843ab49f4c221614fbdd49b3db7f92349074be1adc779f578aa638543c3080ba990baa40235d7afc7bcf276c98cba2e7dbeb802a3a5b09bbb1520bec309911122fc7b509ee2dcc6608cda3fcb72b0019fde1ee4d77494f38056623e4c1485d713373a82910f32389c031977b86e4432fe24f84f914f21376b98bd2db4af6ee74f13d162b2608f411f189e7a54f0b3bd2c4dec9ec289506e2cc149531465230d48b30ce9b6896e6d2f8a52e685d7548f2b050b17605ad61342f696b0326cee010792985ad4f05e53624858a96457fd734995757a8dcff44f6f0aadff7b935d3b77d46922ac857af52d37e40793a03b121ea12ccead3ffe7a956f7bf58011dd459593cb6ea18edd434b756ecae898f1983474b80c97119e86e88e1b04c9719d38caacbfc9046941cfa58cb27b121f52e0568cec26ea8b746d1254f2ae688d0f4f56cbd322eaaa6eb886e4c51080097d01b04e035ec5f4e1f9b378ee4cf812225db08b8357e18c9ff42d5a79b81aea001f2fd8dd9bb6b7a3cb3f4d51eee4b70da85a59e7d7c9fb499a47e6f5a3f068921a441a291047e0001c53de178451631d308ace3e0166d5c8d3ae70508a260a3bace3877f9c2e530350fb739cc189952f63b30eeda833277a15a835b9db150175efc462b4e7dc1a7de36ae43dbd59c3752caacf01a2381b97871a207a2ad82eadac9d528bd550204a9e25f81f6bdd3dbd5709d027e16dd11304e0a79d023179e2325a4c9675474 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert468 : PLift (PrimeWitness 468) :=
  ⟨testTri_ok 468 467 32 0x15536d5a890577782a21bc2af503fa06fdcc70b3a61d37c4748f32abe07999aaacd9f14aa1b249b0c9298d7501808e6448ac24f7e770aef139778ff192275263afc3ed7f69b14524ea1b870e17930d080cf9bf34054fb1fdd12d54d6b6161c14eec9b64c7ee33cb79e48cf708b19c66b0044e157114443f4201631a238e674eda6d23f6bea1d8b166c1c3b7c3a1cead6f65a02197130c9e87120f7d4b664026ffee806686d373c14ef089445b5e23d65203fdb896e46c6a7f663c55f964a1c4d1f78dbbe25a5972578b0d84d610de7440108d6bf29d7ddb43be848fb0efd384ecd45faa82095e8ba400ce91b3cb08ec9bd9c02b8ea4e724a7e54f3fc22571897070ea1acf2b071bdc058e0bbc6c44c09e95d43a4ee337ea33ce3d23d4fcbec1ca95dbc220ee7a9f29f8d4d755c7e716f1fb4fd597d7163ddeafa83788cd48d16e0a8b05bf8f87a1b67d22bba0b4d81682b765c37c36593b8b998310b3b4b3b7033a8fcd8579fe3ea8aa6d12356331f06c352b7c43e853f52fc26dec47c7cc12851f4cfad197bdcf663accc135e123b8da61bac02a5cd7780ceaaae3ae1d07e91ed1d8d43bfc5e4df54606d80f9e55b4ab9156b42d55e1847c3e001f3b5d9ce0d1f6df134ae8f2b3029a9be0d12c5126607f31f256ddc7b53bdffc17ed483970cc999e3260aa94e7c17aa56b712dfdf904f8620e3e493385af5dbaf842972997aaa09e7d66cc7b0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert469 : PLift (PrimeWitness 469) :=
  ⟨testTri_ok 469 3413 37 0x154c66b4d76dcd345efaf903e898582e63b6b86ebc8ed8c813be9bf4964357cf2f0930fc5845442706697fec3b68186588adcb9070360babc9347e40f8bb03208730a031f33756a7565e28284ecdfeb1abb80eada28d4471da853d497f6671c00d7008a3bffcb1b180daaa73d2b86f56c1e8def7eba9d0d50ff7c8aa6e7ea14a021679d6a716f048630db23e183f3b9eb0056baac87701078d43f14cd5b1ca311081d32612417fc994fb43c4672126c41323c9adb82042da461b6280fe78c90c7ee94291cbdbaf05bbee84ebfb334dee9b40baebf4c97e21d26590239bda7199e5fa80f925b89fd1cb3ddbfa3ca32f5d42b6f3f71a43bf87071ea6bb7ed3967f07f5f8b703420de79460e9d50206707837ae715f5422bf48e29e2cdc3e354d2a81dd44ad35e9040bc4c9aaeba2e5cf0bde9e3d362abb4b6ac0d17d8852478b4061f0f6b8c429919033bf6ba84ed8008ff6f25e21d9514a7bac10cf8c27a7ec61b518b45ea8382f7b5dd99d55e22e99d885fea30cd997d9b670606f123926fb445bd4f173669e46a828e924c89a780ef4c0ab279b2933ab77e8ac885ac1dec684875c3efc136b3b41973d663b3cfb3ce13264e29fd5f6a28365b555a7692f8110a6a3fa2e480314da06fecd31c727c846f6448f19be20f997259f9fa8b46f430617b70ba0133db86dac0796411cb3515342aec660f87c34ee6a164bde35c5d7b91cf53cad9eb4bdb90752a3fd02414650fa1db2f1571f47e811fc05db5738174425d7cd69d44ed25b491fc405ae4b5a6d6a0e7643908ecd2a1a5852649acc6969bbd9fdbabfa1da3c748b1cb6b84467d2f2e8a286169e1d984f4d83475bf2154d9410c03ccca4f1d8e35a41dae374dd1444e5cf4d183aa13920d758d59de35ea626b27bf08943f44ad4899fdc0a1b2758e519c72c6561ade7f75a42c90b2049f366a1b740c049b9c0feeb9e06511acb782 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert470 : PLift (PrimeWitness 470) :=
  ⟨testTri_ok 470 1117 34 0x68fa2c01a13d1be9520c9672efd32197a4bcf78c059769ab5ddbf46dd4253b191e8d9174c2172ac3566fe0561500e198bdfdba0625ab1acf65e6732986f3ae766ada1096771a0c41f4f1a2c8bde82d4d1ccf51fa8245516ff53a04ebc2e758971ee429958ce895c59204eab59e4cdccd23ecbe8cdbc816bf102f5e7838d76d633e605ec6cb75dc9a2d3d091de84b214859db023f300f393353f86a695ce1073869106db0e0777408fdeffe6ba2acb8b0e82dd87e555263fef12388069f6961fa3f82bccd0d6fb05441ea0ebeb5345fe7a2155f4606937dbda4d41bdfd722b5f3099e84b5b163781db7eb35cb299e3a39e858e876b09512c8746a5e37a5fe609549a30b7965388baa2fbbeb912076e523e46b558aa5facbcad28a7c78c90c7e76934055cd5e272696a4ddbb410e247e8e3191536d7e27c68555e8e9d94442cc16b359acd742451984cda6fda896a90d75f643fe83158f8fff0a788740ebc738b555479bd189494205813cd824272caff7d598c2a286ed5b4c745c08e4783f78c4dd12d208fe68c908bc7ba524fbb73041371a34348f11ee9580fa27b7f4c2a26d1259eabcfad6f4cd7b7b8f41c88d4bc3fab0f3eca94bf1cb2093e9fa47d31e19a4cbfd94ad0f9a3a447bec78a9984e23ffe4e06863616700bae0b924ca925d22c9751773562a941aa836c65a1289f1efc5657997673e97eeb6b6c20f058d61c040d3980c8ce3ee7011c268f9215d7ef0e80fda61feb956f3ce5d2b7927523d3939ee21df88e53872e44be96305c498ff5f736848c425aa25af36f48598ee17acce644ac3fcc1b0950a3d7aae5b4b2bd6f575d8 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert471 : PLift (PrimeWitness 471) :=
  ⟨testTri_ok 471 2 16 0x2fe4364f6e62c307d26e785a2f4a851b02775df8ff8be970af5a57e4c728ea01cf3b11d0ef64d74fa65b3b495101f2e9a3c1118041d7e741ae9da7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert472 : PLift (PrimeWitness 472) :=
  ⟨testTri_ok 472 4423 38 0xc248a4c5892f5cc56e8e7ec454468d9904cc304e76ef3edc357567967d4883e7e83c827876defa498df89807ef22a64a59e09e5906bfac97759f52b0c86658aaaab2ba431cbad59ffc00a19ceb24c600cc2f5b0c187e6c5bb8eb65b3e02fa62657a47a466a07703cb745bee44370192b10a7ad828891a4706166fb7b62d0fbaae02865c5d4f5bc400edc54e62e091bbd79590c1dc104c4645a5b93818cfca0637ba81f6971daf2b2d8504b1df4fd0924a6b11c384110f3784ccf085f8ce9913f70bd150aaed37029461d72a48490f612dd0dd2cb25050c6e30951993f5e9e80c9c069daee5e7cf7d04e66ef10491ad2c010fdfe9307ed227b4266dc71533ad44bd9671af6f3bba9da10ef7878f00299c2f55261dd28c5b240a010ea1183dcd6e37785660cbd52896d47e4ed9f4cd72ffb6ca48d7dd5c38c77d9575d6902e231f94e3cefe41ce4dfa497390c0c948006831558469a9fae1be0074b6830b02d074bde16528205529fe7a4f647fb9d7e81e7acc573ea4c9272fa93117e47dd42e8c385763d9af147cb3beec3bd6ae73f208f7c9561d4b2e100b6868e876a295096b5e4b2304abc645f32e3a7cf4c377309db64d4533ffb6aeb7ac88d46cdc857d6d805974254313bf6f4fe169b7495ed3bae96425d385ca48ecca7f2bfb88f6221ffa128eac4d676429a19d71df77e2f4a26bcbd34b5fcd7b18c8fd53c033f833b62178450b84e88870860d37fe0ef2a15e84139fa8ec1684d114759a73c822e00a75c1a9d0150af8a89d3dc4448c1006e0032cced82a49da366d41f5b30dbbf87cebba31632b52d6c4e970165f7611973cc12c21ed2c7631398bd6f7f1ace4806afb3bff6352c374d722d86bac3d005171612fdbc627d3b64e48dc8a59c297317bc0139aab0640384bcbd3ff9edb187b269c4a6ee0b0c9b2259363dd6d2a81004734aa8e257bae31269e9f5463440552649ca2c68d6d805dde0f9ec3f8167f4d48c67e67862d8e8502ef748 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert473 : PLift (PrimeWitness 473) :=
  ⟨testTri_ok 473 3449 37 0x28f68d073a05437419553dc47b31aa65bc541eabf9edcad845c1463c4dc2a9e2ba156fbbe53c94e77a191dcfc67a305e77437ea73e7aae607ad67458f7657d573a241fc701e866e90b2afbd5c95478170fd9a1abb64fd1f7e931e7fcbfcdb76d6e2673c040f25248416672eb08467fcf97936b7d6ace1e68695bfe40764dc6b90c47574e8328a88082231ce108033043982cad250e996700f350de46ee9ec33f96ff7e8b991cfc38ddc7297a746fa57d76c071976af404ddcb27a8cfe292551fcd025bd66821ebcd3cac3b1f03dc7ee32d74b87812ca442a1c066820c9076f7c3f1eff6353285548fbbda24d725c1c0f776354f35bb542b2d36fcc79de49008ee2f61dfb539b3a5344f59765587c7a8a95bda743300f3d832840ad1d608ec2bacdc4ec77022e09be7e2b9bf386ea89cc6f5d160219f9d557b22b5b6c0ed1d0c803d9c392fa0341853204ce6051cdeb034bbae8fd07639762ada2a0fed9d14b5ad90bcbe989594ba126ca47a41b474dbf73a8e8402faaf6186926a32bfba5ce221556a9d622c3e90f94706d7be64f26fa793eda8f506469bf4c5bd9a5f78a0c9a7c94b64a4c29308ccfb7f5937b8875208a3f785bb46e33e2114583af0a19de7ac8dc18326ca586966d1c32526407ce77746bf43e972b1b6d1d265f23ac6a60e5c291662cb5c8fbaf6ee010c2aae9ce52ca9b92df26918832d97482da7b88b98edd1294b9c5aded34a0d4fd2e15bc3e7223ba7b2129660ab4f4cb747fcc75444c64852ba93d3f6e707a2d85701a7142aa14ecc8d6c3b8ffc1039007d99b7729fc1264dee047d00f071bc3680fc4a7617c61c8f2d90fb2a8e3c9a5c07d7bbacb18f3dbe6dc7aa69a1bb5872cbe4dd2f5d4d6a3495371b05764766c3d82bf7d181cf05941fc7b9f3af93670d7b9c0db346f671d0ca51f496b9561a2247da062638cac0b92ac4b38efa2b9e29e23994c68cb51fe51951b77ee (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert474 : PLift (PrimeWitness 474) :=
  ⟨testTri_ok 474 647 33 0x72383453615fde9077a55c6e7d3cd2a8442a9de1d438f325ef1645ee6515861479d27b24442570313a9dfb6e8b59c33e287d1f000dac65051d75ea34105cecaa6c8aa09dd82553be6b8961783dafd2e7d1c93b387e5805a5db61645fb1cbdb5dceb877b293040f9aea11bce3887a4def01780613716d2f5de4db08ae7af8d5b960ad1765d87fade84b6263022c014c69711c934651174438337f078d38d6a09a5f84131d9a5b65354cb8852a4e121426f7b2fa81999caa356a531e51f50eecaf7c59b0bf66ef6aa057a1ca9688615511504c15bd637c53994cfef96f0c41729ce039b631863ad6c3e247ed45cb2c78c643d300dc7107cd0e83b7a60879ea1960aed42827be75876812ef75330ed9ab02b4255db84e5c20dc10f21923eae322c41a4229fb8317c9859bc50fbc34b0428742895a36a3247375e46a091540e510c608f92b0dd9a187e5c70df47cb0ec7a45498aacde689a5444e241896be22589ea8edeb5eb9d81eeb01ea3bb13dc17702b1e3a33b6d2018f8ab4efe5a8ccf0036be99a47d378a1d6c8af51fa6275b10a87498d0c014c084b8e0606e5d405a3e2734090688b90c8f9166d4b23d28b1e9f01d3851552f8ed4cec82bfb102ec7d0bd3e739ae78611223c20a246f5baefedf49c781449f7e9b3d785da4e7af4fbdc81282de66fbd69d557861e5d92328f82b7b80fdd4f3768d1dd5ab9ccdf08e477d49d947773e283066243d9b76299c7fe2e7a077e3a5235528bc97e9ff96266d5ab79a6ca97e7a638a4d0d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert475 : PLift (PrimeWitness 475) :=
  ⟨testTri_ok 475 3677 38 0x421f30cfbb036691f934e9192c06f865e641fe5c61614f573f945c48bf1a7a707d62019575f529aa48272355cd5199d384b9d60f2b024afe1c8af14b8f40f3fb786b07b4c74ed3f4342f0bd45997331b8fe966e46706d1c9a19ba67fccd346ccedb6d9ae15790c2efdc061690bdfcbcfc80b227c9c4ba244233b76b264c581b19a4956808acd1aed963be71844634e9334f0a6d6294a2dffdb5f4a50868db30bc5faee54085f37653f5c35556cd7c158a9dca1971885ba2fbacfd0099b7993701050cf963d8e4c92d568a5e09aafba35ca5f1f20763954edee982bbd9f942bb270d5d8435271e1c4195a4987d4bcbd58755df57195d89c39ad21250fef89e77fab11d9d5473d1c5409e2443724fc65ecb315aa3a35f3c60aad851ef6c1820727928c6672fd02368812c2fa9ac03cb3d15b32b6e0a2797a7b1061876daae0d44d2c02cfd663da6997198e16041d8275457956d0b59a2e7817bf1c60949cb821369c708e0246be603b6ac5d6795c325d98d8440940e07c296a68775b8a99d885e07de5437c071b82c8098a21c0531ebce8a765f1d8315e971c5d4ac3698420d4b8cffe6968959076da39cf1165fe5f9adaa1ea9ad086d00aa8b028acac0899497459cc1958601e416c2f7dc89934a420c3a817f76907e4ecadcb2320528f908f36ae37947fae62defcbcbf139a178b8a7399f3b6362f6aaf536f9bdde3915342adb0cdd71b4b154f84f229fb91dfd802cfa0ae38c275994e0640aaada98def5bed082ffabc0a4be227c20fc4eba550ac6d1a2744fd3c38ecf6fddc01c8cd365ade7a95e1871c745f46a25aa2eb5ccb58fb58518847e06591b5e0b0e10e1ca94a9ca21982eb4fc52abae8a4c9b0895412fcf2c7f29a5c5d12428f44363acb0233a8e78085e82504ae25470bc4a73a8c9eae585a6a7888d9434f0d1f6e305e5f38a8b4cfde34110c497275f4a71c5063172c3cb2412f25da1307f03b61472fc75c7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert476 : PLift (PrimeWitness 476) :=
  ⟨testTri_ok 476 4817 38 0x206f0e4335f4bca2606184eb7e96915369f1423c0cd440c5b427d02e393db141599284bcb8fb56032201b29810456dfdfd5625df1584a9017571d000e60f7b030f3c511e2601e0391df2c8f20b4637095a291b2800a92a46a3ecb8064e6b08289f86a799700009961e78dfab7f06ab8a5f8b713f64b59615b3b6ab9fb7b23ce715b9665df7ddbe6e8e9b72e14d9abe4050eac305322a7163eceab4f56376e6c1121b93133fc7c5bca9c33e86204be48c0537a1acbfa9eac20dd749fd1b41a005061c5aa3e1ae6af65ba21dedad9ad7898ec167debd605d07c32324cdbd5dd11e4ac37d7ad8a9a9fb1a15be913d3f8d7521167159c25c6059228182cf257ccf7d7fda87ab89532ad6d3f574667a8c7f83f00f950ac1900a2e1311479e1c7d4da962c3edc87a87a7fdebcbfc3089b2a365f3292f063c009376e978f408a50f70c7c5813c1b68e243f064142f1725796cce509d40aba56a4d465504ff923a6e5ac9fdf0fd37eaf8b72fb51325b6d2246ba9220f33f3bba05f2e128f5c1196b56ef64c5fefc84b39508d5261588e1bf49626baf7cd6fdfef67c35f0e689b04948e5742cf249dd64531c985051f43735e6bfda1088133ca066945a3b0e8fa85d12d0ccca744d33a7c478097652533a9c05a7452c21bd2ee71f71fc8b167fbbfc34e592e9c1db0d58fd0f20a9f8dca117b03f641aea195b2300a2087f12dfdcf40c8cda303b8f3096861d1db44175734157bbcc2d529effedcb767d344fd5ee3d6be9c07fe94524a7248b22aa8a4f887f8a1fd3fd76b4c4944c7bf8a9c900488c5a2a1dea9eb70e2350e8e2d77a7daae2a40d26d77eaa99f9b3de5a71d7580b5736f405012a2d4bc5be7b43624ac20dc96afdd5ebe259c8d5e72f051f6a9aa88f7ea643281c0e6ebf79a54a4d8f82220753a8bcbbce45ed1282677c99f1aa5384dc8af52be82aa75aa2d91c8961ca62caa6e1bfac0893755b51a66e6036c3b7c96b11e1d98e40e4d18ee5e14c02d8406e8c2781d31473d6c9e91cb (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert477 : PLift (PrimeWitness 477) :=
  ⟨testTri_ok 477 31 24 0x2447feb113200fdcc733e4b6ab2b4778b6873faad8248d2ec066b9338ccff05d2b989af2ceaa5b7f02254287a845215c78b689eef6f85c55956770742ffd08345beeac99acf024fe43371a960188bd34325ce994e1aa55ba8e0812fd8ea82534a5a7b5134a7eeb9f1a5735e507581f29858bab4930859071bba917f560f7fad6dbcf36bddacdc5bd6f6ef392054816d1b1f44039c5721f394051938f746bcb2816717550be67c5516caccf88da78d0b1c42c2419039744b3ebe02bbc9451b2e23b71ce313827cb1b5875e1fe81b59a380f70ee45ef19c4af87aad306872bfe5c0c2799826499cd3956411143f417ab7b8741a36c8de4d63e7daa9d735d522caf1a31d7a09163b6b266c371250413a992ed77990d7064ee457d7d554e414e418538059b49892b1cf (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert478 : PLift (PrimeWitness 478) :=
  ⟨testTri_ok 478 4519 38 0x1ac5b50fa95677348d5faab5128b77677f3d5bd9ae4555c5a0fd230c20c759a11b2234ab5d63683ca5c6dc3ea1c54abb0960dd74e4d1a13a34b4577cdae2cf2e5c41838b1f06f7e3dba93e6176d7d58c5efa2928525e57bae67997a76673fd7851e7600b777c22d6dfc77fb6e24e26734e51370d7f0daf6cdf33f33e8e1eca635bf225e6e42d677143b8859729e0a2c4ee84d5a91a1e032654d10fdea720840f69ec10ccd31da8f7179a276984c211ec37de962f0f2a8571b11ee0b88b61d0bd5893c70c3e24cc6c02ee6044406b6f2967004d428e926cb64cb1313291557b8aa058352cba6e1c53736b86ada19903088d741699bf425ecf123c167d0377c487f702cecf083ceef33545d772d001c2eedc43f3a67c019174c137a4c6fbc77f71fe5e696b0ad68d1500cdf9ddcb362802fc2bd445c36f9adc3e084af31af888868457e8fefe6a6f425db86a53310fd19f63fd28c6cd3d546abd2a595fe57ae7faf6b585d013fd5de6785e210ae94de15e03215c6fa9144a13d0d3d5a061d24f9d017595b8d99755903c97aeb3812e514c7fab5bbc34353d9dc1fc4035c60d6bafc11d842c21ac0f0fb027ac1385bd05ee88de9f1e1780aeb3ff441ba7c2b3ecb8062ad9ec63761c73c6af052d88d9a6e155b799c56ec9c967eb38cbbd2ed3c1863ecc6050d6f9306eb2899f5165ee57e6f7a7ddf42ebc29db3f02e411390ef3f6c3a808d6a3d39b15e57bb890a93126334b4e6ce29dcb40ce35046533cfab2896eed853349b307367cfcc71be8dd7777c0893cec0f30436ffb8703910ca3ff97eeaa52bbf6dcb1e5e1a95a809763eb0a765f55459499630826beddc8ccab21950aa706e8e0ce027714ba7aa4d49319ccbd565a432d073c29424b4306f9a5dca127178f571e1a3a19f647cb3593e2bcf5a9de89cf4172e75be89dbfe1a65ff04355ef7989320e8ca64479f197df4b2b8d51a804f4f768ea4528dfb127ac5b708314c8a3fb46ac14929eec30ac89d7b2fcbb496a0a7b4b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert480 : PLift (PrimeWitness 480) :=
  ⟨testTri_ok 480 7043 40 0x57648c5b20b6b70fcc05b014e52d16aadb5ddd83139c901f08369223d17a5fe57ddd402cd0894c694754b69251c284ceb29e01cd8bb60c6716174b114e568d5b3b406a7220b7824e3ce5047e168a6ad245d41eb8fe98c0a6d36c2096a019fcc30622614deb7594dbadda07c531e256d9ceb9cad51d1aad3b4fa826b13bb2bb3bb296cb0c92311139c10cb027ec90e290d9340d9e2c24027efaaf621819f3f2b27e7237261ab5eb6cee79fb8f6ac487ab932570901d381c8997a8c539ac61c88e5087802b10921a2ffa2821de31f2ff4e980cc09ba9832ec947835238d767a9d97377ff4ba9b31a30641440b7f4cc16da684d4729c0450d810ea5e2d77da5a0685a634f80aeda3838ebf9569bf54112bb23c50f34ddd44bf74ea63fb21e7a58ac708d9041ad6d6b69e576d5ba595cec003b92d58a5abe102a9c0e407bf2e330603baedef1a65ea9a1cb9b5458b21377fb3d06460a16df7df9ede6cb241f66fdd236b12b4366259eae1cdafaffdd70d062231d007b273898e325a05db1598d040f6ca2ba7e349154ff2b7e6154fb092f9e16960ec2d29e0672746aa440888b7352ffacc54b73adb530e3113c462a108984676ba961c0c778afc9ccd5bfa0d022917177c503762fee8ac864e78cea0127a3b88abee24661b204170478f20040b04aecb851cf089bf013218476dd401ac3ccbcc3d3cd2f76a640a21c478b86354cc3f2ff6e1174d7ca3cfa082ec4e5e4efeb697ac0f90a9c127b826b22704ae2dd5e596eeaf8b9ac39396b2d5d790ec256bf473d99db297fcb2a399bd7e7a57691ad5b46665655abcc9fef259ea6c2c5c48f3d1eef9eb8e52865a5483aab3c8ec06938ebd56cbc9a25eb9993314f6bd7b9749ec8fb5ce6e3edce1b209c5e69795184fff799a09e6d6d657e573b3d7c86f6798add777f1722b4083200127525bc0fc081b1355685e8b2c67af4babfba6f03590e2395f88dc071818509a84c04cfded230e5a806d854f07dacbbaaadb14f3f89cd4a26a124f9a1b108cc20c47fd677dd0d27da9c97be5a8a69f2e74e86ca17f26ac18cf8ba553c5a9433ecaeeeed84 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert481 : PLift (PrimeWitness 481) :=
  ⟨testTri_ok 481 5419 39 0x3e89ffd4fc678db5143b1e7b5919c9bba307143633835efcc0b9a79d466349e2d700f62d66cd38e4096a974c39526cd436674536359f6c57a5023ee939a8e9ca3fe0fec9f3863f513bd38e4fb672ac0b94786c9e3701ae8b54834860de644e52133f9a89bd089b293901b1770970fb3a75b7249e4d1b1fda802a6a8f4215452ed31432eaebe2003b30ca651c80047fc2a542c2f03d02bacf2c044ffe68af09d2ca9afcf84c0cb6905870cf7934a54604ac674b6e3bd2d7c1de45620f12251d18067d6334692757d316f6e386da48225f28bbd7a25a3925356ad0ae5fe7aec172adc33f80ead562853ff8c62a8e714685f1ed38839ae0ddc81700838feb6eba3afaab4667f0e2a6bb80eeb3cdd702c9b93df2d7e7476b881f3a0db1efc50b5f36810a9e00cb6b599048bc0432b923c0231b5d91dac8e0c3df9978246b612cc021f20bddd225d6195a8f1812ae1177275bcf518b268d2d8064180dc36889d840af09e52552ff16c8e938a33c4d04666da57562c01da0360fdfb994f4f9614b8b905e5b8d2a594c16d0e2872c1b48de17412feb7204f7b7f87f9dbe7ac7a23325fc490207c89c52b2f154767346658515f3a27e51def0e3cab7a1b183701712c912e3414af0f9729368fdea1e4075bec718f8c448fd5e0f5e605c80fcac347a216d923f49e2f019e8092cadc20e8635d8b1e6c501af67e9e2f1c7bed8208ab4471c1478de3ced7a1341c12d85ac68a4768988959f296a51705f837f57319dc418fa3e82e7f7c203a73fdc81c685b3483fae409494720a09d3498f103bf23c5af6ddc047449b09bc6e2f4bf208c0dfad1b1bcc176dc653f59c5c2e81ace7f64d7cbf1ffcefe10c0bbab031ad7101bdcd95085b28675f7dcd89694999415bae1a29474ad515ec49bf9e3ea9d0413e7d14c6ce9289632372a71dfba6e39579506cf411b696713fd1f8d6b690ccc417fc5ab903ae2f84f242185be367f5cf932992bad0140b07067fd216096a7f508a675cf99df697b455ae76cb5d7ab3cffbaf93c6c0558bf6cda8a24798ecda (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert482 : PLift (PrimeWitness 482) :=
  ⟨testTri_ok 482 1319 35 0xaace361f16f1b89c1fa14c6ea240ea6c445e5b9350eb6d02c273c86c6c8d7f2fabd5cbc5e81fd135543f382fe26ab9fb0b90cd1eaecf6255d895e73ae9cd47e3e9f720eacf790e736ce3c98daddea20914e42d93eca86830a5036c4ebdd53df576f2f4cc949d5dfc367cf955e2bb46d0cb9a99074b31849dbd6e89ecd93e839b42119feb9007346ef852f9a932c6cba28ac010a8157e0075d7d8b02d322dc1bc81df9c914b05b9e001d23100111b68fe07fe7834260dc411b4a4cae874d292fb1b66cb2f431eb98dfc45b585c73b52eda7b37981b64babf40eefeadf33bf5d16279613faab654b06b966b869e29e39fcbbf84ecbc38e814575e80f3de3422a39f5f77c60cdc02781d63e575ab498e513ba9b5673a72ae737bb17db0a0c82393a93ef20b871582c8117f636094871b457de4093a4c4c617b08540afdb7e07b7271d0109820b7fb9b190a91559e2235a1f73163c6c25464f6c16fc3f949ed270c6a596cbefc17edc0fcc7413133a1cc785675c8c8704342e7faecdbd28de2f0a24af501c4caabd6fbb77a8cf48aab307e414c90a7bb1e55340bfaecff7d23f8cc3ad85d98b8b436444a6e7320989da6cfea381a7e18f3b7f350f376c15ce2bd6387ac8089f4738e1762ddceadfe6b441079d219baaa90f50c58d7b118e959b81d3d6004dd47d210a1075fa270b457f13ae8933aeb85addf5bd3ec7b862c33a3a133e162bc73ff5fa5248336ebb556e80cb948d817439d19379860584fe0252fffd54d3ea6acc87d7590a1ab364d62837a8e4f7c1dbcab61f94b16bb2aeeffd309de8be4173764c914afa4be41564fa4d2af286cfe309f99948ea0d0479ff969de962b4b05e728d68fe8f12ad499c11781c1 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert483 : PLift (PrimeWitness 483) :=
  ⟨testTri_ok 483 17839 42 0x3755c5a90aca665e10c579885ba87a889d861f913215fb81b07e8444485ff239768085e331a64180a6d3694c01fbe037e5200d3a892e01ddb638434a5eba119c347dc157105e1a86491723b106debb2fe4a6fbd88d0909bda468fbd1126c187a55e83f0063fac07d9e082a39fe450fdb3495baa0b8b80650efc83827cc074e060d44244fa02a9fd0aa592afc76c41d43af76593f3a5361fec6205a409127052d6083e115300e85fb103be961c8d5091636b96333695e8a616d9a0b9e8e7ffcab19f2efd1f961bbc1843c29e2d62728478f5a2d9546b4af7203d3f08838af19d696ae50c517384c1e4da9a7bdd04a1dc55ec07652eab9123b4955027411bcae07f1a71e1f3b3d1aa916b01e72a8352b7785268003eb879525a82371c7a90259b1c31261f53082c313a5e0d5b8e17055c008fe987adff45ebfa85b944fbc1520d2d914c906969ba11c554577ef8c56c66911c5278ec167f2bff8d639b053ec1e8b5253cc306c528d538fa66d4d1a8f5c178612f723cc41349f8ffaf6a5d825fd144cb2fbc2df25e5af22c7866f8d3aed0fa471fb4b26488bc78437c04fdb075d15c8d5cf5e781a440b6302afa30ef65563d59cb411800acac3a80d5f53ca3a9537275b9446192406e3e55422ead52ed2dba1317e91622c666b54daece915f26d2e5421597d81c8908b658108acc8911eaaac61b6015d1d662fd62e0943564def722f23055b8031a7ca4eef9477925e4904dfa1338d4ffe852636e4e96a3ce911619712a6638b498151b6be3dcd4b274f1c0d1aad680854733d6012c5811da08cf3133b775f775f00c6bfb047dc6eb261e613d1b91936dc8d69bf1d369095f38e9fd16adbdd6bbc496fe760619b341ad3bf1da12baf3f6ef000c4e7c0669c7d01217bac734e80e43b22985e60a0d04a00e0d15dea75acb18e4c87d2fefa1e341aaaafe306a729730ec3947838945c328836d4b37a842e15b657d438a624ef5bc233029f6c76843b4585cece1f5489b32f144c1357a3350a2f57ec4a9351047872216274bf9d70c9de87b4411dd32cabae50d2ce037fbff83e55121504c188ecb353e254f19cb548d756a4e0e742dbd1cd05740b128f8ac429f9bfd7d0587521c2469b0cf128a6e102c61322ec9d6080e5122f75e959e0365e0de24cb76019997112c513d7cda613110f299c75b163f8408ca1f990994 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert484 : PLift (PrimeWitness 484) :=
  ⟨testTri_ok 484 6217 39 0x59eb0d71afec37c6c58d5a181f92b332fca1702415c485187256e805be6fb0106a9d25e8d2335770c6b81e86c8fc33872092ce1e3abb198ee75de7f4f6a1bd21f26317a9c486131c4d04916b129a1a331d61a1614fe3a0dd4336bbe674bee4fa752956c6d1a19341d602f33977886e516acea3a68e12b452d9d658c25fa6252afedc5c0f88fd936fb86388ce97f2f23fe679fb4085bc7aed0453454b5883d283d5efed884351bd8bd20011ae6282360113de38556e2acc699774ffe12b139fa9a56a8ba7a34210416d66199e20aca79101ecae886a73422ea367b3457d2d62a6a302a61f5e79344a660b966d42ce063d888d7862c7b50df93681befaaad3651fc407948537163fe07ad8060035976a45b10b4afac268fda6056a182706e77663fe71d63b0ace79019e59e970941e5e51d8e7ce58f8adbb483aae5a3e1cef07101243d123f68be97bdb34f4b54a24452bf2ab17a583866403da7b65bdaae66641e1196d1b90c1ab7dbe90181e334adc76e7473c4b9c46fdf1767cbc2f7f754678f05692bb7542141749cbbccc21da526ccb84b076106b54453eca828d7ce2cf2fc680ceb199f94848890c0915a7ec42a17bdb1899e4ff624249a63e0ba72e5a0283737bebdd0a7552aa2bd7a3ddbb1035f5c461de88b1bdc276457f4a8fcf9968ba8e828b5300671cfff3f5a0f89e59d5e908e37af3ba5acb8da4f848f6da1af6df23f9e41e38f8ee0a754828e4b5794e2d4e844597bb6b7df80cab9b5a217c7c182e585a814e9b31c7fb4b19e13f473860ba50565e8f1dc9f388f152c7b32466365345332722b27e842a8dc97a233447c910ae6d17cfd5e732e9939ea30e917ac27d474e2607b6e284c5f6aa13994a260a0a755b2dd618234552c08c6e252202c4aa5cc39f9a6bc748eee06c59ec4d1cb378808fe43bc0818661c66f88685ca4a1476ab1b57716615654dc9e72c6c59dcf7747b70e896ad992e034b6f71463eec7b305ac10db1a844933839286ff9d28375cadaad1c2ee2d630ef31a7d11423d8310269a77c9d0fbe55b98295cacf4691922eb498abf8b73d4ab (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert485 : PLift (PrimeWitness 485) :=
  ⟨testTri_ok 485 3 17 0x386f3cade3b779b484414b9bcc9e8d5e536243620a694a7c8196d5b7737ec2aef38c765de1b0924ff055a0dabbfe87af9269f8b99f65f795a3fd70935606da0656744c348f9fa4da28122d43c89354ef09198074923901c5353287cf472e847b (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert486 : PLift (PrimeWitness 486) :=
  ⟨testTri_ok 486 6661 39 0xf38ed18ceb9cae700c82e57e3528824b6a52e1e4a0d9ea3a0b14757d930edac2332713f124149c8209ba5fdc870a76776d89160d6ea196ce2acda7693d2458ebf4735249d77c1285f8932920f627e8c9ce663e0f7f4ff5bf24be14a618118c99f53307432134179ecbf3bcfda3952d8534a2ad5b0bcfc94443e84bf5667e33cd48321a97c2fe43cf22e747960da738b5f373bafe569c6488e43ae8db80d50c686cd200f5b0684e8499908deb0a45f86a41d6c995a6e9b1ae1af51e6066e4c71502e1a300fbb164dff0b402e8d817cb8db55ed7e22f342a5311eeaf26fdbf1c11b36c962c89f0a6445f46e2a82c2ac845d9c7bb9ff0a1f206449eb050407cc280f851181151c8859556b723198b64dd90aa7a7d13984289c02c8ed371fd29b2117661af6a577768b8f0c9b6b3a7bf883e8ee0f3c5b6c4823d45c4ffc0893263ec85d5d9dc6a28d320504104da4eb5ffa5f8277f8476e773e77864cfe0e0f0e5fe288c1c7771e73ebcde463605b6290fd4bd205d8d5c29447fcbe708355055ed30fe8080cb70f8afc37b1994e7a57577828514dc5a7e1959db617d9472e936467037c24e3c7dc97ea0f7134eafdd71646586e882ea845ece4889117f36aa0be7fa118c47900206e0bb68bbdfc0d24982335193e0da80a247c7f6ca763db6b8d1befa6a36314f2956bdd2162229457ad2e123c7b53ea961c4bb9876f30b287c83c870540d71413f583643e41f2d2fc9eb0ae88bbdcde4046cee8f2faf6ed9b71af14ed4233dbdd5c65ba2320d6a8fee0f57a39cec15a72be590dc970448e74e93ad27f06f8fad4c731bfdb4ae039ba23d7fbf54da3b1539b9b5c80567e6277f27c930040193c4b932cd6e9472436bae291abac35af375082c010a99cef803ce7adc74cf57a27087168b8a763b4aa28ac7c6442efd8eb800e9c8f88e51a2f98eeed720086801baf3f7f03055265d1fa98adf6369d0723bc6555f492956d5704590a585f0191fbd560a5d022df06012327659d13f64e9cd0d56708279ffa6ef2e4bb750f9c9b608c7e64959cb24fd73eef357d2da17fa2d3b13b6a83d5bc0022c4006b11ec20 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert488 : PLift (PrimeWitness 488) :=
  ⟨testTri_ok 488 7 20 0x1c147d958c5df335e889de1bc470aa0cb368b3807550f7fbbf9dd3ab9a955e34ee34778769e53cc3c264d209dffba50e1551cbce9527f7e34bb22e72b020f40e260bfbb485fc061d08ae46445162d445a6931d975199667c6a55a8b6962ede66728028a086665dd3af97179cc9ad7881ddeca88778fe121d81290e56834df34980bcb6079e716b7cf7f4ae4022158b3eec73ab116dc03eba677dec59245b7396d840db27a5ea95a0592be2c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert489 : PLift (PrimeWitness 489) :=
  ⟨testTri_ok 489 659 33 0x503d039a0128abcccd1460b46087b2705b59a61c965afbc8a45835a70b8e4bba4d2b628aee9b1a43de41e9c1d16081479dcc0ad63f11db89df302d3eeb22f8f8f0b19c1feb55a1fc7fd5adccb169b9e5261597d6a30f5942873759c21db59e83a7d1af233a94d20189a56f03f22df7267a505bef26bea437abd4b54e9fa0c9cb47d0e9f4314ebf9667dc64716a8481cc2d8a8c70f20412a8ccbd6d3386e7ddbed356ef1abfaf9cbde13bf2c70665f30f42457529d4c28c2461a5be96b486884409570cd3de11fdd6ccf8e71c65b9dfa29cebe7caddb80cb5c2c43aa67c196b75c823b327aad9520161095f04ce16c302f4713c9e72f857490c85b3d3ae0138acaf51711b962a4065029f523460a133d6ef2cb2d83ef74272ecda6782b17159cbf3d13964388f45d8edae18895158b96c3f90dada2149beac78f117ff0f947af19df96f023404a880e1aac7a893cdab6f9be8f8fdcb3355c0dbb39cbdda38175540a2ccf55b203b33b899bb216c458be7f67abf6766fdae08bf9725e7c5b7fce5243c15faac2681ffcc21d63131e54ef1aaa96de52d90e36b065b242491c6cd9a7451c01dffadd91721cc5d6783e8eda6b181059f1602f40f26986b118e7a448ddf8f788810f154eb686d6c24f9f60d094da7c3dfa6bb8e4489f60a1c54299cdf71e046cac531127687f3dae4c07d10e28f9d31bfc3ae523711a47d833692ede11731337d62414750542ae9ed68d7621c34a914b99ebf3845eb2b4948747ea15f006291a0a62cc7e60ad25727cf2e4656733e192816712f0c5a1cee0b9 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert490 : PLift (PrimeWitness 490) :=
  ⟨testTri_ok 490 1489 35 0x1587ac0f17908157ee3115d5b3dfb6ece990c52eac4e33542b7c9510824aa4eaa8ee0f1f794d31c18d174d5ac05f1a04f0b9ede2de7149a846704ec8d803f689d4d17b930d9ff781f4d44874ade012d31f5694f667913e13b3682f9be3f5eafc627d56ca4434407721bf095197ebfd8090ff49d5a551b57167ffecc1d15382963d497aa46dc5c196335f19c743e7e762a483b582cd517280553c04ac00583e2d7db1ed98b26d9a3b237a1ef0367bb01877ca4a870a873fcac17632a21237ab1a6da796a6d5918e2b6c152233865125600c0616050ba6a850d09aaaaa560506127d04a59473ee74cfe7480b7da2d4738b5f75ed8e81f3cbeb4e22f0c309584531489a81205259a27bcbd7251d31a161a4d5f7fa036e8fb3c2642fd5972593d5b287d6bf091b7708fbe7dd352712182077d4a67d20970e3141e8b549e89bdeb84f89412bf17cdf15849aa99537d0c932b6a616be7a3a829c2c4aa5ac99ff8d6ff91fe0ab87044c35b0d1fcd44e4234b9c5603cc94130e091d2ffd7b6f6b5925e241330a95dbb8df664bdc2ebb9c1e507cbc146aa42b6b277b7310bd31f832285e132b12a643f8899f4c0a2abec86d60edef1c818ce1a39e4d42f3f41ca2a8080e2c6bc79e76d15669abbeab3c490a5f4a63a2ae4ef693bf9bc25c6ecc34026e73fb61d8a35481f88e4d91021741b1aea899f384a8d652ff9e19b8ce9250ce1861d27e8a984e6b554c8bcfe5ed3aa6180e102967ec551e3784de55da694d9d86738f0f151ba74c597a1439c409c86b8d57d9d4a28b528a8cdcdf1836bf4fcee9db1454550b8b5966ccf46be3ac78ad5e2324aaba3e60f2ce823b3a908ca99d8f3c5be998044e516375cdd9715fae123f5a774b65cb059eae51e998b1090458636622c394fbf1092 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert492 : PLift (PrimeWitness 492) :=
  ⟨testTri_ok 492 4127 38 0x21071737a79e71e5ce05e79b53ac4ab49c0f554af70f56afd79e0a1a6e6f5ad57403b7364e4c7cde81c952465c1763f201eb6123082cfd758eeef8c592c2000a16f32b3b0c8641bd56b596a47d94eea3b52204a85bf489070fad679c615c525d30048a4b659f705456b41abe88fc25b10fba6e04b78a55f3f923426b65e438c22e307af107d80a5ff0a9729d772717200de5ae829f499eddaee199ed2c2b6e908b386bb71938c6941b1788bf52d8d9ae98b751286d6bfaf4af7e6bf1ea218f7b1bf6df10c4fc6cc660dfd28d4204a0808efe0e7b3c9549b2157ced2296176ff3433de61cad6a6676b5bc04a4777497135356aaf1a63f48b41301c1d65d96586afd10f8c72ad636416ca46ba0de956ebc404f93c3021248165005c589a1d393371ddaab1f18f7121f101c0a2506eb8304843d8d1e09cb7cc4d2759d18d806b71553818eba87d6611c5cc9d3148aba833310454f42c96bdb93cebce99664aca58cf61bb04dfde6032273ada36248814360e14886446ab01ba0ea0651e20678c58319bc1bfb293d6be2fce156c498084321385f18218991cbe1e7e6b5c01b3633778a04bf028d33337919936160c35fbcd77cadc65a46f0d36f0aa9d92ecd189536044cdd059f04fa1a8ebfce4c10ddc7a536a33580cc08439d105685bafec9410313b5e1d4517772019ae34b175dda6e56b28aab3f6646b4f79b814a38b27275d2fac28db75898341ab1c39adad5faba9665f9d7212ba87d0f8219213dd464fed3ee0bdb13165bcaf335a73eca151e4f73aa559378d3d9abd2b1dedebe6829a7bace37cffb2a6ce47968d4737160ef40f0c5f37e9d528e605674135f413a5b6719987ee961e75b5713dc837659c406fbfdeca7ecd7e6d888e657a861dd2b9082cf159c497e569af8054e71d1fa6857197e2e89b40c227a85e3a11df50589ce35a53362364ec51ab1f81cb7c560916295d35b8ee2353b77a498c32c7ded9c70d389ecee6f9b824b4779f5ea80c3bb90d8dc9a7d1b2ba9e28c68207f3a2e3a16288cf31238 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert493 : PLift (PrimeWitness 493) :=
  ⟨testTri_ok 493 6247 39 0x10b8ecf4d355b766b95184240f80a8afa6ef298055f722ca6a5aa5bd14d505233242c9d7be51286bed6e4035516725a68d86d36168753e52ec108b580d0295836355b75860ff70490026d2d53a3006a9a1bc36a82a4231dd4ed5da2774bd4ed6eddea3b6d0461fc4f50ea00d2fc9b3a91659432ab6d88152129bb49b301ce878f659a6d35a09cfd6c28e4b665c4160355e9eb45c93facfe9d531f46d3a8886e3b928184faefd41934da0ff783b9d675e31ab3a66c3da5410eba7c23b9a94fc99130fb510b7aa6cd420b501965df87ae18cd8c563f27e0a7a8f14b6e6261ea2b083667af48dbe5ef0dbdd1d5f5012273df6fd17ce8a4e1ca0974da2d4388fa1137a0f964e4dd8f8952bfab7097c28f317705c71dfcc8eeab5fec461b13e20170352b347938e9e16e6b319aeafba823b71416bdb4e13061a8721e57db398cd3f135382b3283fa47862afe67bf366fbbcf6de4fc6e5898be077a66a8b0b88a8ebbdb3bbc0256ff0e114fbb7e51034bf69fb7ef74f3ed92f94869e920f6c0482e29c16767a1a30c92cd0f69e1d277fd97f1c6c7bb34b2bfe892948094b57dd419e19450980db2578bd63099b693b904a5962bdd58e79dd17a7b5ba6742867593f9a05490de64fa7e06371c13335c3ff4dd62bbf5ab7904dcb916d9d07f93fa97e2c3fc0a1285277d0ee2c3758bc68c4b8eaae4bebad9ae40b04c0c848ac38775515ff8927e938cd09ef92cec1a14960e359e78a0a3170a44a97982f92a5e97c6c473b018e420bfd5011b41f3d3d530f74dc91094e3d1604be75c395cf9e4e4534e6a307b20bbb982a038ec43aa296a8846576a473aaf87149e337b13028b4c6b86c08941e096ebe654e4634b97ad826fe6cce2f45d4893e2104e4ca9343ece9a67ca01fb43b4f48aa7d4ced02015c9ff4801e1286bbb7ae297331a5da48e6efd8f014f16511c19108d7be33c246b87fa0fe84626484776f0483a3887e3a15d9037134a59c2e3dba61bc072447650e373b1a5940ec5c2680e39af756e2e4c2128d6791032babca3dcd2041c54a7af991dcbb9335926cba7cb6864dd1e76a53b544526bdde61ec3077e179579 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert494 : PLift (PrimeWitness 494) :=
  ⟨testTri_ok 494 15101 42 0x37fa6c742897dee749e26726a394c5ff03684fa90a33b55b3694acb1a1c76a38d0e6a710088663f9f36c0499e6ccdcdf11e9df916edc7d270b3be6c6c3a89d2023bf3356ce861c110fbf4526aaeb1031a0a1b3a06f9176aa24e0f6130086ac2c8cff3c8eed60f51b6672af6e60ee05f9cc2e6a0492c4bc0d6efe3e7f4e4b405458b0c36567cef8813d017bc153254fd983209a78c5b20016c98f73c394fab009118dc6c3ebb418f546ba5becccc1e5a080189ba17b206b6bb9885f4ead76c63729c6126a318bae19c00133f2e810f24d40288b60805993c11c951893c92ed23e043a6125e563f6a0a93e3bb5538214cecd2150d6161be6f4fa41f91c82488297935591da576bffb283db77f4f657532777e269f7725f145a653b3d7b69140ddffbebc992ac625c010647ff832ddbf7d3ff47979fdc989600fec7c3450458ee53cba20cf0ef1bf2b665d29c3887825510951b52685e39075ccdec4b409e79d18c00a0e201b3d1ec7a3b03a9d469e72401f1d316c18dd4e710c587193f7628fd0acda7c0b763fd6efdb90a3384eaf86a2d34051dc9aa9f0b771789bb389e5d1888ae113d7fc3eab806fc021155c5a469331332e5eb469398a8c6a4c17be193e6402870200431eead1c77d8f945daf254050d2de33edaac95ba7153de4077b8afedb67b4244fe57976b43779db7f5915f6b3bde8514237e8b9d9a5fc6bd4b84dbd79e0084a2c7102f771b03a87e3b90433771423178a14151c945e472d04836d943dba45c6369ad1c9e34a6179ff5c0063869ab3f7f1a1f45e2734d0f6b14ed25bf8087b1ea9bf752a64b8cebfc49f0029f7df60ba4d8f4044c7db464e75d549290b1956e525b48fcdede2be0cfc3ec198ded70cff60b4bb2fae834bb3d99ea7c178b83b9632653e28bd046b04d5d5eb983e45c340bf47acd7c98807f5e447578b64eb0f16f4faaa4d6970ef6b2e3e553aa95c656b27c1cff3ca05626332b00c7cd8d466ec1a09acb9645caaeaadd72bb170ba7dde56fc3d4a34f563eeb02aa70a9fd5c452206e53934b3de04be297e43ef928a49059dab63291d3cbde6f6df2df2e17b42159e62bf6c57de04365bfcddcbc7c502a64cd6c77706370e88054c2dc30c5accdb83b5c394a12142966c18f77dd6de49fd18c80aa1668a7edcca901960572ad7cf0c87a184532450cc963e41b149cd57d0b189b346f15 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert495 : PLift (PrimeWitness 495) :=
  ⟨testTri_ok 495 13 21 0x394d68e4424b10de9771790c0dfaa53c7b7afa89595dac5a4089abe9e52b8120157b5d9051cd53bb98132553128a027249cfb95f488b73aa10a8085e4467914baf6100eca331d9fd6f475a11a75c2ab8714a8a110dd3e56b6bbf6f11b1c37f781f2c1e6156850891332edbfcbce69fe64b2f0f3ea520789f945b68f838928f0fd34898b7f796757268d0e94dfbfdf78dcc4e61d95dbc7ebefa1acb66bfa87adaa12962326facde481a5cad0a942699bcebd3c885f85d6876ea87df78d8f95be507efcbf68ed27d16b39b2d1d3478fc717809f7855f766522512b9cffb41e0beeff13427289 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert496 : PLift (PrimeWitness 496) :=
  ⟨testTri_ok 496 1277 35 0x91337dc8c2336379af9587cc8ac9130d43491fe8fc2210d438981e5fc17469e94e14e82365db893709adc778fadc4625b4efbdfcf433260c7f93d6175398b042f7b71e64784b20466f5545aaccba443fc0397e3cd0ab5020e6cca9021efe4b028aaff7c8d41ea96f0cf259d23eba61476dd5e9e16a000245c556c919966ce7be7d6f788ac9fe49f63a224ea0c2e7fd9b2467a34a7c47bf902cb692c49c72a5f068ac90a9246d87d75e964591ec6ef3781b088fe5163aca7eaf8729a3f1f64ac6ddfca47638a9827ebba5ef145afd9e43f5f2bf9098d62698ac405047d743ecc04d522ea2ec6deebee3d82edab5b3c066ba5b86bef5189ddf274a898f4e111f4634c9b2326d4f19d3b1c4c761f7552d13c7ba763440bede01edb6bdce186c5b74d0870478365e5988690e54b01ce673c0b0288f1a3779dca332383cb28cdc4587bf3aafa750edb93b67a8c1f80acb9900490fe8332fb86cfa8d1b9daa8f9e86ecb3368e3bda28d0375414eb1cd096235f5ae57659e3de3dbc2dbb626377869600ee50e0a8b58af4a1b774007073966a29719a8f9cf7d7f81c3f6b1adec950a4ee1c08ac94fe2b50d39d5db63b04a2809e7f23b15f94fffdbfd72052d1b58ac8c9ae24563ef1af2a526ce11cc19ef5443b97ea1361ee70c119ce40724db5bbe138b440a42aca69a57965c40b7d31e8526d3d96a93fdedf07b1d8cc816806d2952f16d6b5d146c76f576ad3962f46f50bba45ce3655db28c4a0698a3a9b44aa4b8d0e22b2b615cbe49bf2594ade22bd27055a3be4feb318c2f96fb324234ca9b1a53440af0b12245070196e6ac8d5a626719a79956354d534afbe2985c07a56d3c8f916ed1de282d76fcf3bad533860491b82764797d948f57628f3131be7f9922 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert497 : PLift (PrimeWitness 497) :=
  ⟨testTri_ok 497 593 32 0x387ad8ebb45b041cd3483cdc0752f0a2499a0ba7b87711a566ed9d5b936867fece19e46a0594a27dd47dba03d20036406590c83e7e9a7c2eedb3a9f2df7f3f03794e89ebe89efa776ae0b4d5aa952bdce5e2d26d1bb672dcd46702ce92979cb9f2d9cc4b02e638b23219e40a31b19357214639f64b666bc97191538ebfe3c056cd00fe76e9fffa6f14cf562d68903cbe60a53e41d4338f2c3a80b806f6d6b381aab8a81ebbc16d7ee6b6f10048e36598a0aa9d87dbfb504a2b1f29cfa0183b177bf5f09171b465e3bd327caf08a1b3960dddf67563e0acf11bb83653044c66465f1c39564c9a05ce63b282d88124657bd80217c716f024c3e74237051485c7b74c3117201a155fb98064f6b6267517f6ffe08a1a1f9a98ae0eec30544e7f66ba00e4f3e4695125703b94ff1d8e65e2f1ca95c0b599d35e6f8abe23c35cd74ef65a0bd7eaaea198c66dc25db737651dfe8bf592d5546103b442e3fa1216c202cf2cf85cd5e3be6c7479d4a56d39918159982801025437c1ba4d4b906bdc52e1cb08eaa56beb7a86519b102257ceeb56350cf431e15facb4115e99a5fdb15a69f212d1a5cc3781b12508f89da26ac7edb59ffab1b899bf72646fc05be1158517343f59de1dbc300ac98eeae54fc745339057e88749a9355e978e97235341c58d0a74dbc2e45131180cbb7ec7ccd578699fbc8ec91e949273f2e284ab33fd678a0b7bc78109ca0ed62fafdace1b65480d2d65dfc2545f188d75d658e6a1926353df8a34bcd7cb860203d9ed9bf2bfdee3621c77d4b6b56be83ea79884136 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert498 : PLift (PrimeWitness 498) :=
  ⟨testTri_ok 498 5347 39 0x88a306be1d5ef666fbd801ed12bd94a46daf5f5de1c4093d259a4391dd6a008c7e26bf99d311827d665b0537c640cbd0643df83ec04c91222e6c3165f0c5797eca67f850534866364243e9eda50e751cab2ddea0c4ca0c0ed8d2a054f1e5c80af773b92ec8089c0dbf33d3b4e52071362cf97fbdb2a171ab187e3f5d2fd6f28d0a0b04dba1e8b539677631837367d5b298507b0edf52def56c9ab2176f1e02a6b99cef3805c5a976371def7bd2faa6b66587a36bf8d48a2ca108243d6632c24caec5042e197835f82efe26cd78c1a8ded11cec22f6b4dd97b9ad87ebeed0690a4594dcc263f6399b645e7b3d254a74a0f3a4c1319599e0998f1e7019a2407152d6321fbde1904743c787ee0fb93c1da329c069b5b39ed046e248769aeee0d21c4af555ab64e873ac4d60ab578772e8aa920f542a2a899189dd704fef917874a64481ce2a164121d33e9f533be11fa7a0731cfcbe5485b151263470192d6f9e2047f9c2cd2a369dfc1f602be6e8ff9a2db1a77e551467f4750d5739ffc2923df218c1f3c5fea959e298d9316295dda6613aa40c9b31e020d06a3e2f9a0c9c844a3e8ee4104fed7a3039b8782e88bd337436886125cecbb35acfc40ff6e9933898f91325a78f8a73287a12294c9a06d8d5f59a4f3acea541449b0b4ca1d327bafe9ca4852d4053b5638dd9ffe7ce9a2ab898e33f9bba3d8d72c6724503f6808aeb05136210a967eea0d47f8445aac9d704c48881a32aa9531fd1babb2df66110a33836a2587e6db8488e4db081632ca0338bf85bd079eb2208632b8743621f9c52bfde160ce7204b571bcca5b49d0e2d63846cefb3a869ab9a77f67af760645a7ef868484f2eef4a369789ce122dc86752511a867e063100bdb9485721575fd7fb7f32bfa8ff84d592fc029b09da3d843d8bff606604ff67f5f69141ed5ab69f1fcccbee61b8c27097d38d1a3c5a8ada090ceafe68f1727ff4915ce385418ce12634d882ec4c90db20ad2349f74ad22a97d1c1ad77417637ab980d41ccbbc4a603c8b69834df5f389de26aaf7a86fadd35d53d77a8c7af78acb170a628238c542a113cb1 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert500 : PLift (PrimeWitness 500) :=
  ⟨testTri_ok 500 2789 37 0x3562a8b019b71ec54272baa77e1b465fc91b521e1b3e98435074d9c6fdfe992dd3596ffe0a620310fdb5abc068bcf4d6f6b4d91c9f020ed6a3607e523a1ebb776fd63acaa1b84398ee02b64f60f34030c5a209ab96d8503187d75d6112921679ea8c45cd94a32ca69780b408def34c98e0fac575c06488b6830a91f8d3ea509fd9fb533a5dfc7598df180acff5fbf32b355a9946373f2742be7066f4f8a49d33d56c89945f94c6d0f053ff4c80b2d9bcf4d2ae769e21d1c42517b990c9dcb48ac2886974038a6e647d6e7fcfcdab0fb1bf499aa44b27ade22107fef1682f78da9c2d9a454aff557bd804a49699db4f19270eb8b2f95353e33ac9d93a937d01e49638bb69122921cdea75dc6be4bf36e75d6d2db5cba5a4bf55690fbd8ebc665e6eec26482efd298f6eeeb6cd4d8309b094db4e5cd87596556f65ed5303512d1636cae59a4d3bd5b01d8bb8704a74ebc84281483ae8178a6769ea1c0c5f87ea99b92f003d0f51d734274d3da4b8529d3adb7d0b7e585ab7b73f87b22fdba74f8a999775206d1ac4f1071807bf52f65cf38707e739a0cdfc240727e63767e757e51fce3883e25bbdcb9981b00b2d6bf7b8241470c6d3ff4dbf81fa1fede4da8a1f4310f014fe7a956012442470835d85e9fd645c0c3b4706bf76b29e5d4b40106fb7c4359ea97e7d0fb586259dad589b8c267cc9d0195b42a0f55fbcab173f3f953b6bb733f5e44ab908d969e46aab3c92a1aa8a3a64ae20ee84c3350f368ac9339767610af9a91b28cab298d598099c71583583675e4df7ed8bf6294b2b82e279976ff3bf08e49d1049b48f1cb6a1f8ca5b203fb6064dc5551443a330d16c8e1d984bd27933ebf1cc68a9b6ff9f3ebdda87099b4c4a58f918934f4fbd4a3031453735c7c132b4b74717a4bf99ea09485f1315899d5aebb7de96cac4e2e8086dbb096327a4600b38e51ae4e0016bd31d6ea750974754e50cbd9ee0e8b6ce461493368929fd0938af59cfaeb7d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert501 : PLift (PrimeWitness 501) :=
  ⟨testTri_ok 501 4889 39 0xacff0b2108134e5eacf0b71e50b71bd2126965e0dd8980e43256bdf38ca061ff3b5b4c091ce6ef13efbac372163cd7a5759672f43c4d62ed4850b923e4aef1fc1583e4d680745f682c7344a77bcd3d20c1eaa04daf2704c28bc0131fa5b07bd50787d3aecfbab77921eafae80fe828588a7d49810c6d0b3424f9d556ac285085b56cf9455143bdbab4a5a15040ac16f69b7fb580d42a1e171234b1a7f026e997e07feff387dc42d1bc5f2952a81219a2d2b752505e2594651c3aec8c3f5f66a1b370e41da954ef1ad5ccd4e16aed0331170ab5f5c6f47fd7502022e078a0eb5e8b3f748d22ae94996b9dd29faf0e8b7cbf7b40c42b306fb520f8020ac64270d4c64de114ef6bb74ddded3447866c76eabfb562320d7154a502993ee0183100c566e369eea8d54925b02b9e93cdd28917e9c200c90a8c018a05b4c9c8955d7de09cc391480bdf52a2854877ec6b8e7ecd16b609720ccbee6d7463deeb5a5379fe7b05fbc0a5fa0382fd7c06ca87717c7b39b35c6bb4ee35ae5959456ebabe0145cf50d74982ca3f702a776fe4a75bf31ed70086819cca1ce258fee55ec15e041d02dbc098952df1113b3f4ae5b360e46da579acfab202631446854ac9ebd35199ba75d6d1e77869ac589dc0356006482041a8d4d7f1da6ecb6736bce7e449fd0d51f90c971fdcb276e336a052ad8269976661c76276f42b935d9fe04a436815ac164e633010911ecd4bc32fa9e8e8c64e3e4d1bdea4919868245613d36cf837f5788ab8cd11ebbd455712d479e0f436a8d8e41bd79309c8a38d91193db608b45892376b5a09661c5ba429d1ca7bcba7d29f355f56db9d61ded90955797293b92954c9a2bfe718193089e4015060cbe5fe57564d20232cc61dd72fa7d6c8c2d9c52a64bc4d3be8b8b6fca6a42fe82fd93060b72a985b1f6dda18b75bde79896047a2d6da80a2c236bef7bdeff63388c9718522ba08227667dab416bc2007f9bb8cfe5c272e6af482f733f1d78f35603f1b44c6cd94b44c439311061652c82fddc427bb93e1dcbfff20b3b28e1b8412f7ce078f1d98601ac186627e75cade90e59 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert502 : PLift (PrimeWitness 502) :=
  ⟨testTri_ok 502 15173 42 0xf7f45a0488f909348fc8a54b1c4acae2db2e39733d7b8d7afd98c28e2ef84aa3b61a235fb69578d966c6280ef97904c128d596b7c6955f9c41027c6e075ec3277b2ecea99f8517bb0d797337cd75fee601adf69da7e98cf86b6ecbd560c41d43aa6ed2deac77b38947876d06e8c221ee04c02ddf43b3da6cf159a5762e4e10e31cec53843d3e0ff671b0d136681f91f7e4dcd534f7270650bbe056c45a0a25176bf3f621df63d7615719f723d4faccf7853561021785420992fe8786e440777f354e58e922a3e012fbdb910203e81d7cbf2ad1d19f7ba04722836156d4b26d1951c3a72c6624c432276e95c4cc5cf8399e7f86a49dee5a30baea40cc8b4c5bf0a137972a49d501088a769f80ece8a5a83c99c986ebc584176aa8343641546a50219b0dfeec266494708e2313fde9591d10284c0bf3312d885caea36f0419ee08db7218a876f57148a6666652b9219d0da3975545e5ded4628355fc0fa5864c104b8c1f943ad042f06b969e95c026c1a5c1afd0fd19054df84bc40dee54d9f23cebd97979668948566ba78ad84583c348fbc3b9552262cca07042b2e8f8bb53a2acda0e255d0f123e006c7ae4b2e6f086de263d2046c7ea6787970112ab76733604eff7717bdedd77a7efb3f323d86478a214313451d4280578ae40122c10c8bcf72a234b2dd8ec6947fc4e2b73fcd424bdcfbcaaa26a911ada63a5a88cd4b93725d518f356a6f76c0efa6562d78c30857fe9041ddaa56ba6be4fbf8b382404a525c590cdfa7fad65c72b6fdf5e023d9649c3749a240c3779553151bb05ad8fad99a9ce9c4aba7e64bce57419b8a174e21f378c4c1966926987ae87b6e4d9b604048b2fc81036dffea2a85a80476c85243baaf420816e48fd251a306f2d827ca289ff74817d06a8c523a651e976641d56cdf031bace15fdde1ca445bdf41795a117e4dbbe6a94e37b4f5e3fa4c38b35497ac343cd07c95de68698c779e53635235bac78d3f4ca6067b0bd37ab3856d974fbdf5bb382e5ffb80f316265cf7fda744f6e20b1043f78769f9496bbde86141d1ce2c325d655a63bd9fcbb341b89939b923cd875ad74806599ddfeee1e1ec117c0940bb2ef1fdcfb7a081b2e8488a4b474d2d29e49ce4f37316ecce25b3263278b23802b2696c8435eaadc41df3d1fdbc76e1e6f31ee48c900f0ac735639177f1235273d2aa911c7a03d9b1c91e66a22903d42a68ee901d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert504 : PLift (PrimeWitness 504) :=
  ⟨testTri_ok 504 503 32 0x3b4533bcea3e1363f348d6d4d4654621c841c8bb8b6d31354b19e6351e9f5b3db4ddc4cdc7e1e501dd8873aa1795d5a7a907846006d2e78224bd1b7ee4c6aaebf09d621489844740e78dc4c9d84143fe3a760800d6ea3c1c4da6effe8e650655fb8427f115332bb12debf8dbd5fac19ccfb629a381b6d8f82fcd7e5c341c14cfbf6c95d2691841b117473cc7bb3354b930f1ce6701ec39efa823062948daee3be014c54144dfdcfb88419bc25d2b4cc6a18a165616b92f1af7f6e61f2400c48439d7535bb56ae1a3d8417556f01a8ebc1c4f2ff29099c8d2556a9c4687f799ba86d93b536e439062967aa0d869dc143098bf6f18e53ad7e913c21d523a6b231a6dbedb9f05b4195c0c275b2265fe05f6debdeb138a44845b7fa6bdbdcc66a9207f0f792ad3b0828c7b3c2891cbd22720ea8f156f27fcca68910f6a0d0b3b324b53ac3bde21d1f8b6e4a2620abcaa4d9ec5e04f17062587b66bdd84120f8352951798d1e80932ff753ebd9c3f992e4fb42710b42614e29036112e06d7443e59a78675943097eaeff7aafc2485d70f1a4312b6e38de75ce0215289599d96efc4c17c4b5e270bf60376c4a0fc5674d5b0a0589d5e27602949eb19995b971f8895aada17c49c1cdb5a4ec5ff79f00d4ee4c184e4832e5d9df1edc3153df61ab5d9ffdbf24c2553dfe9f426af288754aa8c8ff165e034b54f0d7dd576eb09643624c6e228c1af264506fc7be0b3bde5e2fd2ff741debe08da27c5ed6ad4e80173846840a6747cd6f1d5462f4297a68d8262eef6f10a21117 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert505 : PLift (PrimeWitness 505) :=
  ⟨testTri_ok 505 389 31 0xab3d74946c053e1d8e43cc38568bb7c61e0136466786d7513b15363d310bb45663694daf185b962aef3e5d9bd242a9ef7c00226efa3ef767d4ca6526621d111659d40102badc424b29d08f43b735db6ff337dae7a0909b04913fe2618c51732332ffdcb094ca0e88155284ad672b4fcd24892681598a6c40af7f1047f144e5bd16aca453b42b0b02652bdddcb61516634730ba05ef1e893778a298ddc2543da78cc5eb1863e81026225f438897fcd17c6acdc8a1198c638e079082a19f8ac81f72783470e298bf1185c1ad669c91cd1abc0ac25dc39fd374f948bb1f43488ea18708b1646a7505bcb597c3adcd2188eee25c8d559b2b5554ea10fe34d653a2e79bee283d0a9326193cdfaa70da4c9cd45f9c5f60be5892cbca2f7fe575f83dff600ac9c540e6b1afeb62dba62806be9d15cb6c32f32b10844ba4e4d4e9cc759d799d7be0eb81560c5070cb50c0c855578eba476a490655c14247487c5bb92ccf2a4f1d4aeea299ec51dd19fd78dd73d8ad97c6fe8aaa8ad1650febefd97960583478f0b9a49ada9aa83641d657a4dd5658c31529df1a584cc7ec10bff5a6d51a40e463450e49fbdc67dcd6dcd8ba0550f92f8cc596fdaf0f6c4b4d8d31378cde452fed40f56f35a208bf0db4473669af82a617f1b2b85dc1b55a05ad77989accd2c8b95d35a85fd48d0d11395c9aa27ee9bee5ca8e41af94851bdac9b71369667abce8be8aec688c7bdb0ed2697e294563ddad092c89328f87bc9c19bee767 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert506 : PLift (PrimeWitness 506) :=
  ⟨testTri_ok 506 7459 40 0xadff984e2d8050db4bc7b6b9175c24cf3701b35aa2baf20fa23a347b5bb21486cd2513c84b5b5acf868f47b931c74d248850df6ef6a98269c59aea72fd2a953ec793d7d6df41c70dc31f1b5be1a3ca209c9d5e63e13cc0d58991b7d99bd466ff1f5bfc1e13e1393868f968e382c65a03827ed5e44602148a057ebce377852f93ba28b0d0c65b984e7c194c9d2cbe3987b23183d99913b02506f9af8dfdbd64a4048ce54f2e60e859763b6daa0345818f25bc725d60a4825a4004f47b6192cdece66fa5ea0198aff84c757b11a335c536443692d7b811203dcea6691941f2d4b17df5eae12b4a5b3e194862c78187551c33a1f637c6fd64645bcbc077ffcbe79629077bc894b5260d6e5fbc27eec96c9869dcd6d5d9da32b440b3da0ce7fa9f0505f56b14834f32506d41c5a03d45fc4327ac5e46165cca1753979927107bdcd20634352530a416a384a7370e63b78af0d4a3372a8d4bcca19ef5dfb8166236b96e63ef69c366b2267348572581b9e06ebe5bd9910e3b2d3497aea4f1d46eb8d701e9ef7fc1d4444fb7d389f242256c07ac4d8e92364e434ef3b615a8a6486ff78b199f3617df1471477100d66ca7b8c8fcc1bb63f374526ca288119eb3503d72b7c1bd784e71c8cb0b5a5d5bbbc182b87306d3f21f2109b3f97e9727b3a71abd3e346a3de4d5e99101bd929f659f8c048d59e58c51ca8a680bb9a8265cda245a504d201513b755401d51b1e31231996fa3c943b199ed483f14ebd2ecc4d3a5998d4e28e0f3d1ac587cfd32f8ed9168fe4b4b2c259a25277f8ad92a7d6ade2c6ba318d55bd755e6e817b5de993a5872926da850abef7e04c5a98918489ddde02e047abf4d48f7a3ae86b6b657f7c85991b7d5f98ec1331534fc9af5d2f8d254c38b80aa818b6e9cfb04239f45eb05a8bba9bff02da2840a0ed82db92cc10cf49170f4c1c766edb929a0a7b4362042a2fd24453fedae1b2124ca9acffe745c56d7e306fe413162fb7caba154f9d8615a08b0712c3282fa840fee8b94a7780b65e4ab1016e26485ebf71afb7991d4d54959121e38a453a9a65e06e289d04c163b790257d3c78e7a4f7b2adce0850585172cd7960dab6f136f0d11a5c4ca4c0fc25c7ff13df7f2bee3910b37bb25b22 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert507 : PLift (PrimeWitness 507) :=
  ⟨testTri_ok 507 4049 38 0x318bdf553db7f3dc19b971749d0d8b0fbc3b1a5810e5f1ec2b167afd8a195534003ca721bd871f2a583aabb5f82732b7c2c11c046791b50835e51dee03bc3e8d406ae294a6863f814ea8ec3168256d99fd4a753ccc71db151bcb3f376ccb760ba44cb4eb6ce6bb6705191503d7b1da951708f715742d7847b70d4ab9ca0ca1e6ac98e073bb4de613a3ba9ee0ff1be5178b251a7c12c94a98fece1edf2e5d16334de3d118cf7f51f96da467c7dfb0be5a2b1f2ddb4f0f0dd785212b8cbf56b956e2aae7598bb7734395d0c386615d9a69818e15f63d545c2d0ad1b45730b5bd78b07c35fe1f8b7ff8054bc4a50aa6d240ff60820d2ec53a0e7ed849fd2a5f1cda5eb8a96bd56fecd4838fa939576f17c044d5b755c2d9b466ce63bdd94c136ae20fdb297ed558cd43b36b0caf8b765b7da132ed5c6574caa0e7f29e650f5073ef595fceac2be0fa9677a1324b73667e11d4373a4cd5f5888512727fbbc931547606d4e95bbf4dc39a4d9e976df072068169fcf3f11e9bccf6d5a48ffb65595a0aa94ca30dfea3f94eb1eaa557d9d7e4db58cdabfd293869b01a8b7e7281f5ea6e44e133fd0e1958c6a16cc6066c2b5257e662a5afc0345d4677ed1ec8ed343905fabbab0d60da7be65193cd855ea475cb71b45954511277c9278d23a7c09894dffd8e6014bcfdd5e367543d008150fe7e2f84ca425b91e9b3f861357c4785b0f1c583ee080125cf8ed2d21799e7fa9ce65886853cfc0fd0777b440548cfd9232be8bda4e45598aff53d4c552025e6db0a05c5e9d3179465b9b81bc790010128380f77014144d0d196cfe37e399ab55ec09f7d486207974d63a3dc53ecd60f2ad2b5ea7123bbafadfddf594af464c2a47790b0bb7d160efd9f5a659f858ea4b6a74ca27f235cd7a8a7b7489be9aa507e55db2ff2e549dfb65befb61ddcd35ed1095a6b67cf9a74784f1b78d876dc7767479f0727489f3bec92dce23bb4f191c02e3bcb765e15301212e1be662bb96d2b805b718dbf75d264a665815f446d08e2ebb413707f9f7c53c3ba55074c20bf6207eb803b2aea8e52f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert508 : PLift (PrimeWitness 508) :=
  ⟨testTri_ok 508 3697 38 0x11946f5bf9ef5552e92f2cdf6ea372dc9f06ef4fcbbba3613be172daa1854b8d5cf10a100e446db92a60d753415c751d8256cc28d4fa24a1b5d713719ee964b5b38cc10c56d606e187428d1b2b65a0f23f57c0bb8817e2216a2c7b8c6de8f603ef9923a0d9c4cef2ea4b3c382989321d8696cd40bf160833185b8f3a06a8c42c05f3ebe45e3c9b10eb46de9ee10ceffa665185fa96b6de6b3fda668301b866d0ffb70ff5997d6663a0ebdf0c4833bba148e9ff6a22b82a700db45c54120701c323171430a2345a6bc729aa8fb0e93c9ce35d84bed51c3e8bd7aafef9638794ab277792c3394478d6af35105d59ca201da615d8e285207362102c5c20091cd1b7fdc2ffaaaa7dfa8afd62876f5597db196b234834bf0ae6fd3b09d27ec871d5917458d58f5cd96481ad4e615c12e51558f97ddad791f55fb42f7fa1d8e86f83494926ac5a50f270e27cec8a976b2b5042715ac4747a9128ee11b97cccd6fa7d0d2906e6e6c9c6e022bbc56a410becd27cc07407c0be363cecb6f975b1fd7ae6f2a990ce259dbd7b3c9918504a3c42904a009f4522c7deb072572808a8cb8ca79de5358329dc20e3479a7c599a9618c8d9fb269286959f0a95cd033f3bb2ba4c9bce460f31b143176c37abf865e3471f0b024858aabc385d6b478dacdce1db657aa7bcb6680f92bf23f9a011bbc5526a8d2cf105fb1cb18387e3a06ae4425553e4fa70426ef220804c559a1d027c0fafd9ae04a71b0d29a02149ada17e4ec852032ba04768b472b6441a0dd4a4b4e7f93e341fa797dcf6836ae7aeb5d2319ee347d7b58518150b2083a1110660d9992bb865c6d2dd312e8044063434fab0ebf2ecb34253c3fed6da9817ea2a2da86cea7fa7ac2c0081b2f5b18237d7c7cc15e6fd1675a975bd34c12a955c021de33d4ae70e3564faa5cff6b82c427ab6568f63967c295cdd76d57faf7681d5a240870c34dd2bbcc5837b06a87463dc95180971c3051071feda09717237889608ccf2e7cfa720554630a6fd33b0aa3cc7d430fe190937921a3e2f28735e6aa0595fdcc71bf7 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert510 : PLift (PrimeWitness 510) :=
  ⟨testTri_ok 510 1493 35 0x14a438d8fec9058d0daa6958430026eeef4e5043fb19570e5637e7866cd35417816bca0519541c1ab815ab96fcbfbee304bd33f9662dd262f95f1084c2773cdf57bef42b51375e6405327a487f7536092bf071e99f67f21f50a23805bfbe86d1b9626caaffe576121f179f0b6e1fefd12108495356d47e7ad91d864bfaa36d5093b6cf17b2fd98986f77195ebdd9e139e7bcf8e009e8589bcd3548897063832d24fd0e80885ac1a00fd22f947c88d940c0bbb7bdb5e2eacca4f97403195ccf253fba8cfeb91802b0037c8cd2e05bfd3dabefb3ceddc1e7400cbd39a92f36e55776500c3ec1222d466094e184ea1bb531148d091c2e16025c36d16f7e0036d43e4dc890f5959383ad569ec41ab8a987e2d7ccf5b6c050cde5a36a957aaabf1f8048c12c44911e9bb85ddb27c0fb0cb9cbf8d3c296450b1f12acbad78dbdb4c34e4571d9554cb81940e8684db0a74077462cf6bd25db41aab46ad3b7a5d9c826621d83d57bb09d6c9ce5e1e234dd69c97bee43b1644683d6066ad5947f9618cd0aeb54d4a2b7dc72e5ebace122a1e7258c6ecfa61fcedbe97f5f9625cad8554f4f506f69ca36041347fc4e7eadb6d6d2286cc1dabda4f2e95cf96681c252e304d277c8a26df85dcbe5fdd17aa44bb02309f79961974482e14b00f0a5fb9a31eed93e86adce56baf7a153f9dee823f75e436838b4fe3c29f5b29349d259a506ebb8e1d0e34c2675b38a103a5493669f31b6a8fee073595911dbe29497a9ae2e2f6e79855c6516b8ac482f51ff3aa247bdafe1e41e60e593b81eddd786a8aca907734c5780f310266fa8f3142fc6303d3f1fee650c5dfee5096babecdc6da4b1fceb9684499cd58545ca9d21e8320a829736d6c374cc4890123f70788fbf89d99671dbd9f415ffef464a55a2d4f5d7aae8254d96b8eed83306b6aa63bed58c62d00b6 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert511 : PLift (PrimeWitness 511) :=
  ⟨testTri_ok 511 2011 36 0x9aa151084ed27ce3ba94a9eb52b8f55a050e4a39960d8a0e205882bd4b6f0037b61c823d72e1ee2446c089c7fb3a253c78234e05a1ac847f487bba0397722e96180fb2d4a5793be13414f55eced01e7768377c076eab49081aa23d5e9c53fdd990f218a948ceb8cccd70f1343f2c1d9d3da935fd6fda105af14392dc089dd5fa902e75c8752c6115b4cb505b94e279d861059be875b1608ae4ac6ad148de20939c451dfca4bf2ac76d498f9c1a6dd67b546cb57b65291cc8e7d8469edb9e8d7db1eef78760aa0877a5d8cc9f5df019c67cd646b3ce72f8d00fbf0851216892f58e598eab4d8551c7d321621243d21fd22a468c7c1f8f06a7fb63500ec0d4318e4cc8f2cb1233e71a2add996a2f37d3a5636c5db968139b1d17242bbda047cabcb9b7cd53b8c0bbaed062c045fc924ea77951da279dbffceb4a914b0c79010efd47472bdeddd40ea6aa6adde3a73a527d9b825fc8b752fe6cf00d00630c576632e14a58d23f990ec91a574fb84ac2b64c971f83763a878be545e39c6db82f9f95b1570e1ed553aca63845cfdb22dac29bac26241cc0bbd1691fa15423f97b592a067cdeabd79670989934b21027cc9424bcaa156aa0d9807d18f3f4873a86fb92b5b8a7279705a57ffdedd7bc488e78f4ed7c603c760f99216724667fb2139dc4957a21c49a2a8a34b6afdcd640b2ae2acd577cf8e3eab12de8d36d226928f762cf74066bb1d6f6d15ce72d61e04450de83e87c0144b53b090aee47b245c761308c51409a01327458987baac51e0a542b62be059ae7afcd802d9239e54051f6a1e1eb649ac1a318b253160e706d8c81ad167e42ad16d70c88cfb34c959b3c666e76a9d8d16f88c6b1c227afe895f03ae8f64b380c55a7fb223b99eca0e558d5c2f678a6fc5281959aa527cd9090ba23a8eab1c6045ac6c62e9a143d731843ef14251b02eb6c18d8c1a0f4895157fc16db422fbaa3791fd0276a7d577e13 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert513 : PLift (PrimeWitness 513) :=
  ⟨testTri_ok 513 9199 40 0x78860fbfa3795901702800c9d632207f3833f520b87410766b73002849528ad07a071b480dfd7ea2594fd3329804ee716b772380729db5692168a1a54a24968f06f647c54cf2065c656231eab7e43eecceb1b0e560d8ba72fa5263cf58f2e6b219c075f13ee1dbe01ab11967c8c3063001934f35ee7c1bc4c999e159d947038fead740e0d3963883acca5779c29701c828183b5e4eb89a038fe6c510b3b59629dc649b024261f53fec1cdee4d7c5964bee0ff8fb8d4aceeee86aeb20b7e1400a3fd069f764e45e93a8b7c80c1c3f1c729dbe8843319ef8363564692ab37dad3adddc9dac34ed56eeadfe53103a7b59d60974111929ca3716bce21ca41cde78a1224e04feec07e8478d400fc36480965d0fe4fc25cbe55dfe01251c22f89d36ca7792749457139a9d28af4a1e65d308cfe1e069e8df1abd32b0315ea2a8590eae5bc9573c2d3d7f3efcca4acbb92c35d179e4b09760b6416a8ee56c8a75d010acf9eb12d01a144efff24eaf7b5283639ff17373b1239e26de5c854d62f0a69b3dcbb85f98218231120675c7c55e2687ecde45dfbc5e0657e9b2cf98c646438214eb47c8029be86dee08aa02657b7f9ebe611896fe325b486f7e6ab37904ac61a28ed9414d80c540f9b28f19876c5c67b38c069360deb9c67d1fe0eedb238cec4d9b7b7fc461a28a8dbba04cb9a1d7b90f7afad92c5980a92b749b8f0377796c5f9eb8c77cb00470e4548ec19635f3929a203618514b08dcb234bbe8b55cc70dce04eb260048d6e3a2813e3c0297c0ae9a088a49e14c7a02ad6ca5bcac958f175aa0d7ae4d7d6f2ba14ff5a89a5248109419f95ef5823de7b8cb16e91bdc8ad607ca030e051f393d57149b7d6a07dd9671d5bce76f8195f9a6a6c2420310d22c71a79a9d9ef390a60f67c288db4fba3a22ddaf6627c23974d5a73721080e10a4ebb8550e37efb7feb6d2d8845e69b447044cec9675d3c9e412128961fc959bd6bf1ebe85a20150a5fd9394d8268d70bc0587016086773cc3fd884c18d544d55646e323d39686aa9699ab5495df5035f6b760ca30a4b4c0001847a22f094a09a51ee3e05387c77398822254675e5eba579e509d4b1bc2118503f58fb874e9ef91cf167329a813b0c0bd64dce8d4ea18adbae23035662adb8cf89a4edb028e1334e1bfa6ece65952951d9dd9cf0c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert514 : PLift (PrimeWitness 514) :=
  ⟨testTri_ok 514 191 29 0x7d709feacb74829edd8b15a3e09513cae5ba461513d93301c0edbe47d78437107c65c2c9853195a9b66a5cca968ad702f8be0eb11f7678b77efb8d65c31652fb6e63b4aa2bec7a3f5d6a0b50c522388b7c6e12efc01b73478059d4dde99dbbe1ce872917ad1112a1341ca93b645bff560ad20cf33051c4cad24588a5e0ebb32760663b7ba4c70f81caf52eb5a8d9b17a216d37180c25aa7b4945fdcc63b824858e323a99804a23db916cbfa4dec8574062fe40788b51ac71f53fd3389b8f47281ae46e733c85157d55c43ec99b00d0c871213ebee348ff8ad4066231a0809c4b07211c92b3f688721a19259dee086bc444486b7c5f59b6761a1c8cf04ba036addf952b656c2598d6db786eca676a79df5dca3e6a96677f2a8b55b2deab52a8f7c1708e3646d2c82bdbb6a229d00aa59e2fbeee3f4a41dde83fa0dcd41dd2a46d32391eb544804fa09ac562967c8a011ce9616206c87f70ea66c2d58773735849504519f09f6d015c3b5cf0c7ec30c668b8afb4cb295c5625a9b49a13145ab86d5cc257bd5e30ff00460c5d257b538484fc7d5d3e8089ffe458990e3e70ba7963df32325012ac472e16d8d1949fb9feb9c2fbd71e7a4822217193879a0f0c95324db3c6abebaeb92f5f1d9faed1b05033f865332fee9b48f1623073ea8e4bd3f910947b94075c3 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert515 : PLift (PrimeWitness 515) :=
  ⟨testTri_ok 515 4889 39 0xa14fafc907cb08d1bd30b37459f8d207d41936f5e03ee0a81082410c42eaca0b19bad23c281cceef1a8fdfbbafcce8389427f131629fad04111f8f3057b16ee9995efd0b9f134d4234e0e52c155afbd6b67132f3c81979c44f32522abc42579f8f419101a8ff2bdf8b52c8c4929cc03b0b08422eddb938c2b708c86d417ccdfbd19cdc5a746156e9597ccd630115678260d988183d257d51133ba38c022c9338215703dcffd29a60fbc8c0e0423dd906aebd8722439f1fc0d3f37e69416560d533d8523bf22067f46598f64134b43e676c94616e79edcb368abf3e11a1c0de5bc4020d378d26e27a1a51ad8ea97a1d262ef8de6521a2bcecee9bbacf14843f767dd0f80625635e601ea53b9d3d2f99886865954344d09d9a8253e731f961d0dd6f7210326229cf7fd3bd543b3c89d107f1ab4448527b05bea157e455bc3aebe515781d9591981a93014ff4f6d8b76f85ab122abe0f124cb846083320a5cf503c13388d0a79f05a1ebb84fb03f57526e2f8a32da493177edf0ea4e168087f4f0ed11472ec19c665a57ea30db276ef00ed6851adaada2f84623c6853e32dc6024fda086b4357cc5e9006756688341b2035fab14390fa661a3872c5a536c9e5d49d83bca2e76a4e42fe0e2bffdf6eadcea81dc18f67cd8dfdbe78f4c3a9b650ca60486c1057c89d8edc4ed1de98942a0d2bb35d4c8f97e3d969c05439980295ba8ab80457dc71def34c7de975030af84c38fcbf159c4461f5a01c4c24abb139307145ab6844aa1ea5ea614742d1c28048b1c79f6d3f079488e1e054da5cb53e8f92a016d2b9d38809802e7376d6490043db57940e238443c6493b1cc63b6fa60cf2f3fe70e7addb96c246340293c93e410298d5d7b390c8e6c8c41c85ecc5e881e1ec2bb3a8053bbf2364f34a9a6d061ce1a432beb6dfd4bb56d8b96bb9784eb1b3be69ca4e2f6bf078825cb3780bb9e24ec7cee27f353216feaf0b55ec13e2151639d6f78d48bb083a650448b51450ff58036f4613195f6fde17250b606e79536ca3695ca9fc60535e0d6d8c2fb4e54493b29f9b183b98a9521a84884a80310eebe667ce390a0c73e0e577371775aedabcb0c1966461 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert516 : PLift (PrimeWitness 516) :=
  ⟨testTri_ok 516 173 29 0x2a94a6549e41904d2fa344ca379f76d1c335e57ce7091ed6820e7bb769d7a62d03b4b68d68cdb11533ca14bd0eac7e9ff09e9ae452059aa6463cbeebfebf475e83a56369ba94985f117a29216fefc2c234344f1405e96071076ec9cc0ed2d914e96ffac2e721df90e75461a897c6cb007ff06cee72e50d2143235e7e580f9ff94b559e2d980b8553e92f762734c98c006cb77d578bf890cc8b18f6195b066c7ea167f41ee4a4fc8b9a57c56bda5428a1a40cbed8e3352cc60d7213c583b4e4472e3c9b4d43bb12b5d22bfbb25d6bf52d6c2b8366bc09ee832962d5ef4d325a15ff7b562a2bc868430541f7c15acdc8ba7a9396ef1076a7d72b4f98170ef90cb39374d5b6931bbd0de80ba97295838207c367bc229cbf2af41b1c2ab89b3426146740b38e5910fad3367f85826f328c0791b01789d8c1aa945bbc7bf82fc39994d9ed95f58306806a1d118a656d311eb8bbe44b16034d262a2d36d0ecfecdea7f4b5dc6f47bcc73f3e64947af8412910cf98f4a824e76545d02a5dd88b3b057d0a20e5531c2efd4a8e69567a22f191bfc9609c37fe43434abbba8b8ad1b734132ae7ceaae0154ed8d489edaf880a005c7261463f72953269ca269e05279f0f7def7819e97faa07eab4c670b4ebd0c8ef93bebcb12ef8907a24a084fb83cc5556 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert517 : PLift (PrimeWitness 517) :=
  ⟨testTri_ok 517 4391 38 0x93ea4e66f18b703cba2a8caef937c5a1616566e826d579af367b9b8001f6b42680700d3a3d10cfa8ff261f068e73c75f30c5753d59214cde6ee15d6a5dd0ab082cdcc71b226869c604f99fa6657ce6beb3dda771f4ea545316f16d13b33004ba549c0b29b04c519eea65cbf441ff1491451a7fac5ec8b50ad3e8b63909ab573046717fae38ef2a8c8f66c58c2da506290a117b30cd1b0051efe2a62ddd0a918649fa24aae3217109dfc420c54efcc60a8f08b37d5ddb5987b736d754bc1197a92415ada98a57faaa502ac937e4cb92cc11edda7f1306c4b122074d454012d8ceaa8037c7962244cad320de313745dc4e3804f106fed9e896af67115ba6f080f9a291dc993d5dbe7055d84d1f981495fdcfda9a5365eb532a81b9213b9caa8aebbd6a5fd5b1ab077fcba2f35433433a25731b0be93d98f3c6a4530e5e0e449a0b7da1e435b4c70960bdc2091447a8144ae2f7a134d0e622d3fcfcb047b7974669a5b0c2f510dce41b1dc1207985fbe01e695f68b6f2ebbe2204785f6955b20805432c904829f65d154417147fab21f64a801e8770859ab4dc5b01aa0a222d579bf33b2a226c4fa41ba302a6e84b676e99efd713f479888092d8109a453ecb00bc7e3007f62c992b9e014aa1b0270907c2a9a66b0c1a6bfa042777e56d3cddb53ef6b226fdf597a5d04f67f049045d2e501d620f56a82b00c69ca5d2e8dfe42aaf541e93fbc5c52f5008e69d33d83c89b8f108b5747b53602693723ada1e42f45655ee7ae4704d948483b0955cc6c300e1d913f32b10636c9942fbc341eef8a1e74db2c3c2274a8b1dfd16c2d507c3ec7391a80a424384c297c9d3ec31ca4a4c5a433b16201eedd3be19cf6e19947ec7a311c6600530753f9704703940b4bc6e52d3d1c9816e0efac98c4357a551043f8b21fba081cf7ffa1c5b1fcd7df6a10ea2f1c021ec44cb0538fee27ea738b509188d13de28fdf69929ec816e94877041291c394cfd05606b83c8b0674b838b266a9d093319cb81ee6042c3a7c5b37619ae20e7faa3e30131df458060bf2669256fe8723b3785c74d540a793bebde18019ab2f172752367c74e0c01cc8e45cd (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert518 : PLift (PrimeWitness 518) :=
  ⟨testTri_ok 518 1319 35 0x1bac820c71bc6ed7e27c4dd4ee094ddc580051e131e9e92971c1c7baf523573e02fb941c663854dfc24ac584caaf9b0b3fc623937fa479e2240dd02ae5f18bb49a910f330a27d4007a416f9745ebf3494a0d7a30a6e60d0c97cd161c9498f41212be9fab1219760b8cf42e9f89532a71e87c8193ae0380f1f049eee0ecf7ea5a6900fbc7364f3c409007cbcad8ea92d9a6ae6f95c653e1c3883acee3aeae4394858abc502352629d450fef6c955537be497b7ad49e23e1f7483db65c1f058063c36ca58898667d2d2c6abffbecbfe9c8d1d156aa5fcc551b52412b7cea10f4b038bb0a11643495b860c6c8c0f6e627e277af0fde17013b6efb233ac4ddee2482e53d84f8f541b879e353a01ea7505c512953ac7f8a984e49977a1aa33edfce3deb41f9eec0ca1a261d724e213f5106c14f40021b89c3c23c10e8bc512f8a4761649b057c0c09b173f0c01d15ba214d373effbdef66bc637bf7311617593cc8e9d625e11bfa3c59ca2cb13ffa08ac3d73fd2672903dff2da8d959048187f91f89e2456b5ad7d185e697844236d003820bbc74558690e3181cd82ba471fd675ffdbd5f88c933f80835167e1153bd39fe59528ccafcbaee278ab62aae90d5463ec2506351f9e616625f3d3c3865aca5b78479c7959a024ec964693d2e1daa9abbd6362f0b998195d98b52be10cf748d9bd407821b3919ad3f1b1479034421dd3cccd02363ce6b71fd88950aef588dd44367755b03906214705d14b578d04d48732c603a1c2eb67b3b54fe57003321534ab5931c240f966fc06d5f66ba69d64632a547fe755dc6be4127736e79c17c334c351f01e73a2f6bd88e01d267bb9b808ee4a4fe73199ad7278c0ece717e17a8a8d85870d8ad6fd61b6f8d9e778f3532c43682e6222dbe86d57b7f1f2c6ea9e75ffbcac924ed8967e597860ece7f7e6ed90 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert519 : PLift (PrimeWitness 519) :=
  ⟨testTri_ok 519 14629 42 0x11d42b0437c0bc48cad33a8d22e8fa759e0a37bc84673131f414c0f096043bfa00d93a84be1391c57c1f87950e2844ce1b640f2425ef9807952c04dcf9448fca623c3ea8d45a02a129aa874123b0a0fb5a735cd8a2fef6e3064cff583f9c806441128e41583c927de8b70b2bf98ea82167cc08f08a2ff16968804f0012aa02d40b2ce55db70dae3f0b2d2cb12abe3f1b2b20b96c7cf76897e41551b8abd1aa4fa5b0783cdf704e67a499e1f61f8590c6f4068748756a85229a5d63d5b4fd09864d232dc9eedbf6a16c75cd5d63ce2139f6bcc456183bb8cbfabba7dca6aa2d0bea524ddf680b57977b7c930237b0018d9b3d5fd6d1a477c39a4055d5297a5dc4b4440fcfadb587f007496624379960199fa84bfb3f885963921ab6c0a9c28050441361ce2e0921c910543bf5ddddface17ec62e2be5b2c4bd52713dba83318a2f176079a7b2121880e86c5a272041c670201e89425f0b8d1ca87e2e49351dacb77b073f438d29575ab1fb27faf3be37c538697f31f6cda3af8c71c6b600d6c210cc28cbc1c074b659c0fd5b5ea181cbb547f4db55810e81d5a0b0da012574254bf1ebd5daae6e56f22f9f19c2cebd6dfb0b7b643affaac86bc73850e2beba496a2ea7017c17ea15a685d330b983d141c31e229560cf235815037827bb546206beef175f8240c7049cd3ef3589f3799bfddff32f90867da984bc5cdc735ee836b08ab4b644bf7d0cb18a0250e865e88a091b8c2c36ae1e89c6f6587fb6fc47d43989730b1bce66e3d966067978602e1bbc0082bed588cb6c133e4b11385840e7240b42a34f2ed9899fbaad9c49feb302bff674ee2487383f61a84e2d083252d93ecef5f407574d04a43a6b86584d858750dfaed8b0bb2e0c3b4b24f98163f36d89f4d4fafbe97c60628532aee49873bb32ed6eadaa8a59a01b0669a6a35ee0f73d682af1149697059d320a53167d1eb422c757d7835124dcf3d4485b330042b95f5ec62a5940195e67440e8a9a0713367b23c269cb471db401ec2ea26410201d6d3a70eaf2573c3c4f61308c23ee40e4c34828006a687718b1609b68fcd736cbf69dea5b3b709d78c114fe49cc3b72e9c9bfae16c65b7c3f6a6e36b66b816b4febbfa364a7cca99f083a527046743e64986ff8477bc6cf5f567eab4c5a0b27d824d5bb29e7df08851fb3d17bb571488260e50247e6a86026878617349071256ed12269c4942e28c640a9b8b53f48ac8794dc12b42194581a777f1b1a523cd2a06d37d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert520 : PLift (PrimeWitness 520) :=
  ⟨testTri_ok 520 4349 38 0xb671f1a637e7f92dbccc581308e0d2a04f36d9a9a70df8f6d06ff5848fbc7daba12d66759a33a3289800dc60acc38853c4626d2aebbc2191cbdcd14d561e0eaa10ebbaf29b10d0132a4caf761bd05f2c162b7c30d0e7d2d6cfb759b9e127d3b7f21df57a980072c78199a5a6a15e5f858fbe2dd5253f4a0ae11bbf8f4cfe9a35e7348116625b78b6e200e5941813bc81aa97de0c17eaa255b1ad9b40f5ee991ec843a3986dbc058d100faab2617bd227b89b1869414939c2cfa551d7395fc4179b8f34e793805c819dba282b227f189f8579ed91e47078f59b1ae66f3c0c89eefe2cbb23827ef00f468c55d2140188ebd401a47a1e1ae4314324e56f159c532df654ecc67670cda461d50f98f9a35377a31772f05c5e52e6c486f5cbbed60dd28a7c5fec2414a81119974cde78bdf7585326308547f5a760d0180532c5983fbae6cc526a84c54f88621c12ebe08bb141403b187642f7ff808aa4378053394a2353499e5ca9ff832cfd23f4950a60ad0dc257a790ceeb1571772d5e592769167a4c013beae9283487c5e4d0522dfd05150a1607bcd42683658ef09b48164ede568b91f03b4ed02394cdcf2f95f6fe96d206d98d94b7c1404461c34764624f9fa034a336ca5477e7088b6cfea14d4ae9503337b35843cb95af6eca4d40749f58aba1aec58dd31b3c9c06b13d36e5abe8223d8e82b1e44181ef0ad722ef9618b250545f5958b4cbda419fc8d240bb68ec7dba3bb3de789c0c25585d19eec527260d1d04ab4dc196c4226e8a12de27942a43a06619bb4753c6965e729eaf9a118dc8a161ffd84a06af521db446c5a46de461061fee3df5dd0a328c5e9a711af7af3b533ba410406226f434438d7aa481d7fa53b55f9acb76516279e2d507e5bad392dac63a4e51497be5dca4eedc89c6a329c708da3159b2aec513fda181d46a7267a9d1872c203c67757bd37fde502181737ad056ab510ac5df5eb81f4221cfd2437af7f7d088d42c41e5f4911f696efa15055be7f1da15a56ece775338cfc1e5d247fcafd9f6e56d8d1113be6c35071099a258297de5a10885f1beb137d854180ad54f34f52ee009d042a0a24d5b9dc02bc05 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert522 : PLift (PrimeWitness 522) :=
  ⟨testTri_ok 522 7213 40 0xcd619b8d4babb7466db1b4b228608e98554634f1096b1f20b0c9d7daf9f579c03a30e50786f90451596ca5e801377e9497e011da5ef8eaa01eeb99ea353cc56abeb4088673806de68366c19f93ee942dd301fe98f3c3d47e52c514cbec8ad4746133d0488a0375a3426cda5f1cf62f743dc0be5994c4a50c404abe69070edf2766b0ab01914ac0b863c9dc16878183a7a018f9f50edffa8521eabbf7dc3c45a88ff69114cdb33af373076c25f03945e7b3fa122469df095676b77f701f91a9000f43a3e86f36f34733ea8f9a86bc84b6d483049835e4214d7efdd6fbdc91b8f1cb65adf480e6f99111a68ecc10a5df429db372f4ee9fa6ff282f3bb20f37e245f4d7ec3a6a85fef706b841930417b3399b538722a97b82dc0ee6a5e7814c795159c3f1db2abbfbfdec70cb369b409be9a743a81bb3e311181d01418df96da6078c3ed7d0859cc2e40ef811499852c169e68f20004b4355180f211cc402cb9f20c97591ceab0f5ed179886a54d32f2dfe73d0a6a03ce7027b5dd50d137d35f62832aafd2dca5a5a48d3bc1a260c87e2c0d7279ac74f66a1daa3becaa7e102b2380156c9608ea0635de062b736aa046e6144d807262d0218528fa9f3e614a36af2d753d44638558486f9f3505b9daa8f04ee1d569bed7019455b0afee71add24340d1fd2061eb0d76217f47269adfa0551b0bb2752c4e5eab9a5be3af50fc9f4f968f01252d4b90c2450d5a4d1cc9b3fa7476b61181e3bc30922da9b528c273288cfb6218fbb766a1e5a6bbd728448be484c9b4fe508e30847cae2ba6deb17821e90a76bfbb80901eb190d455b2bfb4e3913258995ed5b59f4919c6dbbcfd325cd68999f6c36d7598fbdbc9789f551969df2ef9b83d6ab8b6bb3eb1b8e802ee8bafc094bd4c9f7e19a8dbf643e254cb5e0eaadb4124f3438dfe12742e4410bdf10f56e4997b2cbff1dec56d1c0715de0a769bb2036d0c9c6e3f630edd9ed910677d6d160d6661fa411e3fd1ec0b58732a0515a8f660093597bcf32aaba075a6d61fd31e98c31a6385135b8e91d847fc67a0dbcf721ed2747cdaa982d893f022a1808f3b41b2bff5276af034bcfa26e6b167566f4304a36a2597cc6209e2d4aac3613d6aa7385d32c3931b55d051142570f24e737cf5a61b90da8db2a2bf9c1fd21b22a9740 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert524 : PLift (PrimeWitness 524) :=
  ⟨testTri_ok 524 199 29 0x233d58d461f88b0a90a4f879d183242ce82e1be90e1ac12b3f06a1196b5440787ee827e49a2cfe359acb0165996e74e315d4ad0709c0bc557bc686bbdde58b97bf73a05e5822442a846f6399c414d8217411e796368536236a874f22d1a6c637a54a642ff13c8398703470a834001089ff74b33f5e440fac5e04b51126cb8ba1e5e3201a097774b68f086a0937fe8c4e7579a10c1900944a809aaec76ad8561e0f1da801174037607482f9d1f960e0d5e30ac3e4f0c2fd4257fbef6d5df731a544c4330317ca47770f675135309ba4b42fe38ca19f62c2c586037caa3f7f58d40ab75adbfd85c86db119eb86d7f6714dd2af6ac4b82b854dac7d991abf8b6438811951fb3677d5c3eb14d8850f20135431f8c9ed7da922d1d8e3c8e252479ad3f97539d5e033e275c00bace2f48e18b73f2a7d023e8a032d256254a0f8991996242f5db196cc5ebd9e1ca65484a9eba0d22ceeaec2ec71d61b587fe332fe3985e0d7542773f62e3d329f51b671d62e2555a53b546509e904b16645f77ecce3456e25d7ac4b27f2c5fa274b1833123007591bb24285280ab402d35b8966403efde29c4a9413277d696f2eac36b8711514b791fc64b8e448bf92218a862a32c936fb712c0d42f68dc9ff0e8f018c2e528f6806192c19619b54d644826a9b2c3c3857c47fd830ef932e0c6abd60eababc3e2fc44ae74 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert525 : PLift (PrimeWitness 525) :=
  ⟨testTri_ok 525 13963 42 0x1967673ebff1cfd04d674ea4f53e00120bdb093e0253e7bb0612aae60df14c7a58ff5eba9e5a81acbc7b13de1e74bae18aeac15006a8f51bc3c420b4783a3e523cce29ba90af40e70d852ba7b7654790cf2e352a8c396cf9f7c34dac51072e00dd3f1b9445b372376fae7567cfb5f7717435b7431fadc7a4beb75b4fb90ebe5015e1d7c0f9a9c9eb0d4dc2876950352aa83b151b884805e37707f6b50a896ecfd16c9063338541f48fd7ba47345ea4ab263a1e25d5e374ba8a57094912a9a9dadf326279ad80f6042fa483c2356d1f44f3760413f641462de2c8290e89874367b12688f2d514cb765ab2adcdb0213ee6d86923271583f271d2c322abef4bd57339a69a1708348780683c6e21425f92d3c6c5f8fcb6625affd85fe2e2e695805b3560f2da74d014e3328bdc3fd3e9673eec21466afddca48763afc0d9c7811a18f8638ebb7901f93ffff3b21b60a5982744394908df2293fa34e98990f4e682423d8c533d16ea6805546f8783ef5ed45f42adccbbc3cf86fffbffcd9d781fdaa8197218143c0fd6a898662f590f06e2e928a6df0398101372c3ae2d6a2522e77abcda3f2c638e438e3e0a7cc50c92aa51243a79fe683f5d9acf5420324ed40b989d063dd1262b721023b0a6859c43da1fca95600f519583b4fd8f06f7db04af748948d6c93ac76991dc7ef05f1d81f257297095194139f934bad16da7076bdfe26e1cf50429b555d43f5516a78021c7d127f03f502a91f4abdb274bf5d53bd0e02ac7fdffba3b4d5e3f2cc20b6dfbb21101753ecf4985937e0a6e6119cf16062b28e66fac95a50abed4962b424bf86cc5e501b679f23228cbe00498f2b855c4e6d8b06e61cbde96463b31f2d5f92e722086cb79b1eaed2717a1cc81f675da6d2e2c8866c6cfdbcce7a52679dca58e455e5060f1dff3670be7e5ae945d3f49cdaf18a482341881dcec6c7b3c38cdfacb9a944e6198569db894ee4ddc3db6968a98bc98e81daf347bdaac4d1017ae32e401ee7459e7cbb134795495fa7652cb1d37a0c9ca4c52521774af96aef1ec3e2335a576f8def418128bdee73867ef5c9f0cbf6ffae5c7fce22ac61518c4b4147af81041499cf46c6a9e9e771f05302c23559e41cde898e40f8c47fa4da6ffc53850e264284d766f5bc006e124f7ebf916a2b096ffe5e70ddbfa6df6ca8807d1149151ae8b3244567d6a25671e0d36734aaf8d56156d5eb9d1e88b04b8eab88c9c5d9621bd136afa7e289aa5be4dfa442b5bb71d909092cd352e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert526 : PLift (PrimeWitness 526) :=
  ⟨testTri_ok 526 269 30 0x14252cc9dec5189ac20914ade8a87c22f5db4d5036a55272effdd27b3ef00e61ab90eb831e50520c43df0a3a0c1ece3757b681ee88fa4c250be9fac2aa2a2271e49ae92726251a74658356ffb1807022727fe5dad2888537ad570c39a853dc9148bec163dc6d8c3a5687906e8453b880f9fd78d1559ca1bcb95834535d74e4025ce81ba95de03bf5818d91e3efbe8042f172a359c4b17a9c57262c456ff30aa586c71153c5a2008299f25994b1226c544ca3baabf46122003f856331084587f306142ef6eef497a449875da5c966fcd64eb38b5df43963d8f655da7634385adf9256e6535bccd7595bf6eeb1f7d75b0c0f7b365195ab19e671b097b16ab9ab982a4b79d9d65722d85ebd92534e4d9fb38db8e17b0e701c232df451c5564faf9f3b99d470021fab3e563882829b88e6f092161af86f7f7b47fecc8cd8db110130c1028e6ec94b33daaf1b7bb284300e8377945caf677bf71a0c2b8df73850cc1f879c3427c9c57b465448922c288852438e2fbe6001b0d1e981b844cad803dadb5e872c956f551c9a79e6a18935ada5deeeccca3c78e93bc0bfe3ab67e554cbde8d24309d15d82222ad2cbca63abe5c1920a3801589a23de7f1dcf54511348e17781b240d2d4ca61db5a2ef87286b5b720f9838ec74046db229ca564898af038a77e51afcb2bfa29202cd37f917d639219cfe03f3c13af9de67f7386b4ffc70787b7a13f5dc4bf806c4bca716b312cefc9eb60 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert527 : PLift (PrimeWitness 527) :=
  ⟨testTri_ok 527 181 29 0xb5c22121611e2605212493468cf8915b81ca63a1325b0bb158eee54824c43c49e842b2c4c3c7635dfa31c06cccfbfcaa3c3eaceb4215a43a6f1bbdedc7f7d198c048d9b6278cb07b1e7da1038766ac15b3bd54a31705903a9c4e005a41b95ba0d3f04136aefddcc53cbf122b054d3d55ccc14e3de3fdf0cd57a8494e415d8b466976e26fe56adc9a46539d2ed3c2452e5b99f43addb8be785e0bd118e603b561f75283a721ffed48b234f40bf6c5263f9d493673ae21ab7e32b68fce6d2ee29c0732ed3bb8c7c817d69be8d2b1c7da4b1af0a0266927e74fe01cdb0cb265d869ebaf608e9e3150c421eb3894438cb7673df079b31998078502dcc9913c9c2d6a6bfa4ae4218f51a4d29e00923679167f36f0d31169a9f38496becca4b7bf6eb3e566d17e26238aff1a0d50f48fbc409eefe58df1d7c55da4bf4d916682e8e21e5ab24362d678b690bd08e341b6bc840cb922f84b33d0fe43932e07a55c5d24ba247084cff6180254616cf73392ab1f108385626ecccc95e4eb815b5ba4a513e691e2e08b190a59313612cfa185e59c8f41a8085640d5de9ae2609acde318d24cadd816db660f4d9db7f0a890ec96480b814c2bba422a5ef647a0610cc9e12abebb6099f8c3e5b03f7e674d21ef6abc9c522700d17e71f79c5b8e76d7082e458009d18a24bcd1705411c50cb13a33 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert528 : PLift (PrimeWitness 528) :=
  ⟨testTri_ok 528 293 31 0x6647522bfd090941771d76e7630ad4b2a40a4cfb0d98fbb0fd1f1acb8f60c6bc2e10ae0273f5caef16edab339035dc57c24383924fac1936b5240173594239c3952492b29dd9b632dd2d28aad365f50e577151940b7f495bae6feb78aad0721dde8ca587350d16b88154d9df3063215db83a371948983c0a4e3da8898f2252e424d34819e4414b236ad5274a1a36927974929b5fc6f772aa43fa477d8c1b85dbe7737f299aa72e3ab57a6b95109398773b263975e21e0c76c70240a457d2f8a731303571b7c3f163c4786fd97962839ae6e8c56cba0fc8bce53f5cae5f47b0b53de3508d8f0f874da02cc3728760379acc3882584054cd1a31f32c1037139c3df13c5a8be39a1574317b345c88a4edd9e64cc26772373004c3620c65072f80d4f37ebb25748b248038ea34d27aba39198710749e1b309db32774a02b88c01e191ac90b200449aa0238b355d5106fccb7a4af45209a9090a4b83ee7926d48fd0b85468c600a72b19cd11bae1dcbb2f02a62c0cf1ba1fc9d2b078871288a17c521bd04334a2490ae1d81854a5291268bde0aacfd7fbf98ea800f0b4b59b62a99dfc949afed422d2c2f8a17deaaaf6b610ba0c74d6a51390a68a2a882808ac1d34650c0560426bb7264fed280f4f6395286797e601fe1326c1a6eb33568ca5c2c6128833855d16a2c017f25fad16f052b8781556ba265dde9d74fb5757bf70f8c9e07623bbd220d305f2998584406f580549256f3df2daf40251df2f38c23 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert530 : PLift (PrimeWitness 530) :=
  ⟨testTri_ok 530 1087 34 0x210bb0bfcb64e4a279fb04da5f9d11a2cd7317fdd367c2b9783a8b76775238ff204027264b844e71df7098afc8b896e34d568de383de5e31b2a9627b1a3a37946a764333e8d6d6c01b7c3ca2f492bf8f0752211f22013471ba9854e577ef06081756d1c077b86c83ad78f6eaf8afd3884019599a34c0e3943c657fef92f3653207be85d7cf4066129a1e82a70cca4cbe3f812cb74dd5db55cb1a87b4d635a4a7c4e390b7235ba53f27554426b660084f2af291c556274d6cf7e93bfa94891560611e0d29cceb919aacdd9419364fb94d0832ec1c36ece4bda0c524b94ecb4eb617ea626218f84d738b49934b3a11a22829cb150cc4692b1946dce44717b025b955170431c159bf887f5fc00ea76c47e3505b0fc6c866dcd37d2f5c45b2b6388eace99ce2430e608fd7a0c877ec55a7c079e221a5895ea6776c41673ffb626951dd072fa9fca03a03b6cc81e6722e837a1e790476e4d42fd03bfc8a6703f53a9bf00604b532d09c06ea70dbfde2a88bf697824d603bb402776ae99ec994ab94a90f84c8757ab0b5f78f1dd5ecc217605ac6b7bdf2fb4734d591009aedc3180a016dc341702156c91923dc7dd90b50e0d73e482baa1fb10926161bc1fe69ba64324c8cb13c5e875fc22afb5b9ee46fc4c5e0276a8b6df41b74e043e400577ad11d24bdf61b8343ae58e397d9fab5b9bf79ff64cdda767bf1d0ab242ed19fe680452535ad8c9f8f7d70e28736cb258e9c0fcb2579976d965020c60e912487c8578aa1f3e6d5d66d5fb1edd4e00842a567da680e5dde7255e3c3092c73e60f84e3d04de55ff376935f5d3510a827eb2973bf95c5a86ad1b3b1b0b32a5fc0f089eb8bfaa70dfbdaecf5ff3e2e43d1480701be3bab5b253cc0aa599014b113acb705a51e0b647f1d8bd4ec154d3d1f6412f401bfbb1e921b69dd30ab2859b18 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert531 : PLift (PrimeWitness 531) :=
  ⟨testTri_ok 531 5303 39 0x15a092f27b5fd30a4c6abcb4fad4dd9cb233239456ccb9fff4c65db976e3658c8176ad918c4ba18f165d6d15c8f99cef78ddc67e1f454e60a3598ff0550e6eb1453779064401ca2da88da57fe56a8ad503a500d0b60bf2d5b49defc0e1e1d18ffbb5961d53e5537605e9a65455f768ac45e458d2c2cbb0366f93ef3031348518b6984ea4892e6ee38521d96980b725cec8806ba38a0592de55e1844c26a105a05c1dd88ac9bf0cbdf7f0aa354f9e2c05b118344d24d97089593c1b9cd4e25d133ea34193140e16eddba14b9807dfe1c35579d2073d469d36edca24a162e8a88d387bd5862ff6330c54b9872bebb6c064c889f543f50f10df016e431d5702b35d33a7527c6ba9336f13ec2c196cb5ecb8e6b4128f423911d420aa4049017580331847f8b7789193986dc8c57b19a4e9fbd745ed7f84cbc9bb46abeac0c976fa02c9dd2c168afd4a999706e23768bb4624baba2a31a3174b503471432b701f4564adb2913983c9b1e7d5a6a357edbb12717b4aa875183db3b57b7c65cd1f1265f22a465d667348e5c18a7fac0068b9ae215b8a19a6b52ff7bc4132e2695624fa7328034148b299ebb4adfad5042480cbdc72113a23bb1b4a4ae1556ddce087ce13894ab68104a6516b0bdb854a7fc4f131328cb87b458cfcea09345267abca9f39224b63b0b3c5189257c4685b53f39bb0005b0132ae46ccfd143364c6bdf36c97d484d6023d77ce08ca8a70900076fd86eba2de8052140937ba333d6791169ef3803cdebd7fb145832052e16407712bfcdb95b570b0e5491103dbd2adf57136a419e2069be7693653185b8307a928d10534f697d346536a4df8bc43f517169b94e16820f04f6faa6802b82b9c2b78f4e5b0d07d018ea922f85a3b49fca4ae4471c388652b2855c750a6416fbe221482e50bc5fac675c65848591bbaaa92cda5de58f14db5a0f3244729c32a347c6350e936e3250fdb6eb484770342593dcc9ee5905b46263c17141bc3408b1524e34e1921d1911c8fbd97937a271128bc1bf13d13037485b9c4ea1b12503b1810e9a3e11e3f1324b62ddbc9793ada841eeff90cbc584cbe7751ba6fb335ed38d15719699252fdc5cc7100ba76dc6369d5603f50679c96455f5c8b241e6d7e72b509b32c6535a57b45a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert532 : PLift (PrimeWitness 532) :=
  ⟨testTri_ok 532 2 16 0x8a7dc5b3e9ebc67bdc8bfd63088d4f026d0d2bf6e70da00a236947d62b923147b0a1cbdd08b2ea8c8ef8fd03ce05910d57e701f5e8f251a7b117837292fa358be621c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert533 : PLift (PrimeWitness 533) :=
  ⟨testTri_ok 533 83 27 0x27e2aca03dbb6d802d83c4f9f100e284e19d19ed6022460c5057d995b50e64cff63f16ff7d2b8ffb917f145426f27855d8656a0b1fdb7c57948ba9c277fe978b277b3a80f1cba876050383059ab6b82f9a7a3d447a11805eeeb8c46323ee9b9d12af55ecbad2bf4ee0cac4e5ce84f7552cad72c7649b13bb9b6da449de6314a26af41b28e584e8fd1a2dfbfa49341572131eae43dc55a3a78f33542de335af3c5ab19773a25d7ed10bba499abfe1a01c4db8e615fe72f27cbf8400a85ad904bef09f9b105b383d8904ba28a9ca89c24437b3fce01dec15c36a2de4d40c7fab60ae42d805333070673475e5d65ba3c01deae4491f6b8a476277b8cf30b2f3a452218607d023a14726ad3cedd670f6d5d1a22b9dcd1a1f7864451ce9f7de32afe8eb14eb0784ad2bd995d413d2fc5f5a7e3f47ed3d3792af5b5f8d8b9dec2ab0488d369d81e2190704daffd8a419a9cb501e2da0e62441a419cd1c5198ad41380909c1003da1333f8debbc6d2ec367cbbada5eb8097a7517ee0fe8bed10a9f696a671893548026bc99ddbfdd98ce63fe5e86b1265cf627ba134a3e72c325ca7232df5000b054438a8c8e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert534 : PLift (PrimeWitness 534) :=
  ⟨testTri_ok 534 83 27 0xdacfe2e328128f08c31fdb012e82f95435e2220f3bd287b8bf9894a73489b25afb4dc2eb798ae0e6bf954c21078f84f1d5f4c7b642b5dc023f84de6ecb9dcbb58bb9eab0dd58fb1089494ebc7a48efd89e6dca56e0f90ea38a87b679c4611b20eec2f6ec48b4d8e14babc6804d7bac357843b6c9e8352fc764641ce42a7fe9d57e57400638ad9d6314ed7eae15c55e011e6c103bec72c2901442f95c144466a664c54fb1bd7658465c9453659d58e2d9377856ca90fde38c6a9e4656de70136d00ed3ae4f0da034d18172dd94a92f4afb92eb9b1b86e565ed234be86eaad6cb29d9ebc613cd354d9464b821d69ab131a75d2b2e9d7c8d14733a7e55b5cbd1064a7a6c1c2df515beafdd2bb219581f46d60b3cf853468636bc17962d5cec86af8d3b3d0d07f923b3beb6c385d6273d9b351e98710a39f71c2f0ead2e7c84df307afcb265db1f1fd4685a9c52d62e3ba56a375036b6fadafb69a3cb478f79e41858ee090ec5741e4903ef9196ff29975200597dac5077671e2c8de1e3106a7848847cbe26e0f491fd07e83ebeaa9506e3659a6524a924497231ef391a3bdbf1db75be424c78eef47f0b32 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert535 : PLift (PrimeWitness 535) :=
  ⟨testTri_ok 535 9029 40 0x31d82a976cb72538cea72eb12990b85ef6bbcca2fd82192d16b10669e6bbedd9542514fc6dadf938eb48e4864bac594195fd77b10289af6939cc9ab669c055718c856a37147f59f58c030a7388a6be89d641feea9acd05a183ac5adb06f5f76f4b3f431383c197184a1ff39c9447cca9a8d2a487ea6ef70c70224d768f96991dedf091ee2bfba47da37ba7fa7017991d91cd8fde6e4e2bad922780dc590238ea2dd5f7d8f8eaa0a58e525f6d46a07cd02d8c2d22f3ed9f55de0f51c3089d5abc59904fc0c2b0b269f3cc59698aa1b5187c2a5e45b2ba81cd9d2e2c3d3b229128b1737dede369b12ea6ffaa7244d4f905ef312d3813b20683acd91bc0c071d18be0b2560ad0e6f04292efc702ec0b6d84937f41b4f948150fe130dd429de229e1ae9900f8ed9fd5d10eb838ce1cc88ccde0c4eb0922ab56716eacb6be3f7d8540769fce567514269b61310f74d9d34a6b002605689c0e9e56692e24283ebea5ce231382b79f3ec507171c3d82bfb3dadb1acae519fcde9c24164648891b1eb285742219edecac72bb71d1dd07c11a42986b1a40eaa57863a17629b1498bba54262f4be3bb6229dfdb5f7d4a9928912224a541457c5ba8467348e57b64fd7a25dc5ba21288aea3896408af82410f61617770612826992ddb994769353bd9b4ebf3797f777cb177932dc89684fc846b0db63e1e88ba587dad3e8bf4465fcd987a60e4122f8f52a10fb016ca9f0cc5988a6b341a0eb1ffa1240fbaaad82fd239c58545212b3fa9fa819c7fd83bd956e9e923bec2cbb12c1d76af04e2a47e734dce388e3fba051e150a3ef8b0007cfedf0ac0140a94c36356e4f0304c4eae055d84152610d61e4ddc7df4bbe6f4123a43445afa03ce7c061390f5647ada27f073c48f06f6b58af5cc723820b087d857bfb3cab31bb5f3798e0ef52ec4907d2a54dcbc4f3089788f46ec321a57ccd59054cb3e2984815fa0b0a4368b6b191f3bfafedd48dc781140313cdbea8cc41cc8ecb870071f2e8bd1adbebcb96635fb5890614a295a15fdd42bf36b12eff5870c287c33c70e3f9da72a2fe0c4591c94461c319aa0680ec7012a712d9876665eb0e9f3519a6513ded63315a49482de2d5e27b057f10e6d423974fb695a75fa972ef40f09dee2dd8131dcf169f97d0962f4299c04b4a39042b211baec115ee6801c9d7ce6a6b173bec13b7cb5ecf5dbd28d861b564a244e3051aea8779ec1d3149c869e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert536 : PLift (PrimeWitness 536) :=
  ⟨testTri_ok 536 1429 35 0x295ab4965a13230431f6d08baf9e8856f998f297357e74a51b77774c022cab4d677ac7c1e15045c97dd4c8999a20e3925f006cf17c6f6baa274013971697add7bfc6ddd297b0a7b93b80cc0d4e9e616a262ae46c9496d4dc20059dcbe10e5da35931c5bb557dc76b3fbe773fa77a88805ef38debd87021285a3b89702fe08191b837fc7511e0cdcc1b0943f3000d19c4b4e37d120a8e953723a3d4e6a72bf0f06d7ec7938ab6c1435aeb7a1f484670f23b26841d9f15677ae48e2c8832fc909467ad168691902bc2ece803f50de598bd332c7c271db9c950c5be4c7b802910614040830e211b65bed0958f45c8b6016f85932ea024806ce573798034cf052c532ca2f70c302ed8ad7733f902e8c9a071014549da9e5db0da935ae1de2fb702be29c716c09edc90cf4aec9304f73be6e28928dc5d7cab4f02dac7a204a86020f5954faa9d75d8f6e5fbe393b87e882a9684422da118def8368895f6ec7e429ca1d98ee664f5712f5501dcd0f0c57b6853925534d3166358fc7116ce4820ba65c2322ef6373dfdcb3d8a7fd1b3b2bc62aaa166bc802ed19bd677dfd9b938c7096e0c69ec5549e5538e99c56d3c11188360e002adef94d75d5fab2657394772434d7b32ecf7a5844cd4a545993c3ee6d680f22b8b69e8d442f488230237e4597e6f1568a99e9eed94cc3491f521b4a2ce4c4a9d0af64f211997ce58ab209ef33c131ea0726daad07530bea68df6146c9f388cd71ba790dc40e57afe886d0cdd86b7af6173e0887e7de7ccf098f61e1262684a532660361553823e76a0b928dbce5c7f7ef63c1c1369ec34219fcfb46d1ddcf97472b47c6451444ea7b6bdac8248bb788465f5a4047cc8301ea448a67357fcfbc85e1714d354809eede64d6043a522098fda177c48e304c09e52b83fee4db8e7705c50c278cab8af909e545e173915518695e3175b8b445acffec8bc53522540c711f27bef519b0ebfaa31e7c18 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert537 : PLift (PrimeWitness 537) :=
  ⟨testTri_ok 537 7369 40 0xf7401a5c80cb79a3bd03b0205f06719258e6e9bc90ade6ec672c34e05fad1d22847e051e7fe5ea053c1b768cc4097949aceb4f961e0a4d637aed3ce127f209a16c9761fac4af3e54710d46163345441725c904b41d4406e965216b5a9fa88089f22ea3fef1dcb1127fa76f9cf23fa546826376a2bdf03b8ff3bc3612a926eecc0701877cd64b3ba59a137bea9557dfc0be7cf6afffed393a23d35a7c2340cd172d151cb96823d9d6760acb01a1634afcf86ada71f10919f118939f453b3fdda32993503afa8d848604e6e7902691e13ad7cef6d144f65c8dae915ba5f41922761237af176e3677e98f3ac0e9ebf287cc65f52e3b045915b6564d408aef46da7b6743338e07baef3c4bbc74d1ca0709e87ad250ef269073ef2a3ebe1cfe88643e5a647c8621fd4b4af0cb942001381a1b392a38c7e606110163d3f6bb44dddbdcd3359ffb277a29fe808e06724e9fce2e935a1a0d5599650d317896949dc42f57f93df10f8b173d5b21aace71f42f8c934ba958555c9783f71619510f2b0b3a1b82df430ed5e010276db3c07c86ed642c52df16041f9c82a2b1ffeca93baabdd1fb7a3262a1839afd23bc3234c8cebe801ed1a2c6c0bd6ac81076da3e36e29395ed909545550c1b9730519f43165381e3a2eb7ca924b7509a344f7b8bbbeb674b4d6a472f6da86296aaa0c283bd1f2da449556c23b5bb02d3c26ef1c78155cd37b166fde0a538b79ad6ba3b55c847e1ba91e91de5a6d386ae7b605f709b5dad79342220506b67e2839f5989e02d294d8a850d934f492d41406e613c6c9def2213aa73f1df709f52855114b375a87489edb13426dd2e409b2bc1e096bb0392068116d8f51133df1ac7ed0021c73c0b378c3edc1be3c7895c9a46196492578ade3f5b819d680fd4afba565b9ddf624615b8d035f72d891384fb7432a0509855688bc77c52a10303cd120088f9af020f5b9456074eb4689d9d815afd63eca5ead7895b4ea8e23074f5c024ec5f747db331904f31e8ed4b0e64e948a981201bb39c6a7af13af7e1fc43a8a2d807ec4bcf366865f0f430c3c5c11e4430d0dbc17e1d0fde1a61a242687a8830284b8e3136b466a5bd6d8a2834efa66ee4949c597edea617bd2c6d7754d5f46e877f06f2efa073f21aa3b16fe02e0bbfc159baa05c0d3c8523a1770346e04f0bb4c8e311c24b7a68193ba889312348ab23b1b8abe5 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert538 : PLift (PrimeWitness 538) :=
  ⟨testTri_ok 538 769 33 0x240433a7f8d31b6897a43fe643c610242310c8d7a33c84bc7c62d7bf6b5d3a56730962d512648166b0eea9c07835c03ca730615423a3843e3f57801a9d709c3d228830c1042ee2b46f380e4de7a5c431dd376cca56878ea9d7c530e435aa0c25f8e75a0b77c59fc54fcce993b48a56264bf6018538878812c226060f385382d861450323a4283fc62c63a45fb6fadb1de6d8ba9c0472cd4359b23161e2c225f102e80e7abe76b92bd4ebc9bb3fe7729a558bfa9095e00ad3a7c2aecc0a6e3ea7547ca0409dccfcc2cad98e47353ea55b3641dd4eeb146f8ddc712dfa172e6238e4d532de02677b8e24512af081002b4ec1ddce8f1c0b5e8f4304c9e7366d06622b7c97afc906579d6a4ed8fa4aa8d2876254d925b112d8f5f9fde8af00271d2afd6c40846fa24e35d943a9b9641b9c0b4912a66b493dcca8e41b52b92c527a14dcb10287d74715be6065b6deef8910a90fa4e5197a83c6c2270c5cca5b443dc71c2db9edf67f116fc980d718987218b88be39538dd717bbfca34f1864785bb87321867a58d0bc86aa8f51a049a24c3847d7e9e6f12bccf1616b90079fccd570fcbb3fd13542dc29ad834d6f6a6d33f5b1c8c56bdb1038088a595c08077e975f5196200f51514b3703ba677e9724122457e80eb141a2496ea0152ec8377bbc11c85f21b0249e61ea2f6218d1f221b9d09ee4f3a44ca48f3678b2382c9773093d901dbd9f2f78ccd42bbaf8c9ab22333edc5fded0070d2155d7f577900f6b6def3d34c627078c53244daf74d54145dffc2c5348719fb0ea28792eb40b5f152f3e835797abd60ee7144bf7d13410e42c45c20da8922f7160db9c849d59613e04490fb5f60ff2ed7abc5bfe7ea59dc812938054ced970d122ddf005a78a50d58f8fe04d4334e2e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert539 : PLift (PrimeWitness 539) :=
  ⟨testTri_ok 539 269 30 0x2a8c2e96ab6fec2fecf2e477e96d8b2de15f536c3ed7054d5cbc24020b797957b5282c26e7109d180fab4ece5ebe4ef245f38051f06254e3ef7a1d6c8871980210e19913386ad152f5f862c2b508f1d51c787331520288acac76889bdb8768750aaaa6edff6b2b8baf09a9829753079cb0d1d0e3b6855c0162523e9b883c7c3bd2f3d6207b9170d97db1cbac6b0695e9b85b4a87fa1aa0fda7b5716bb17c27e665e4e6d74bc22128f6b776b829a64aaabbccc6cdaeea0ca6183a18a22a40ee5fd39963c070181010aa661297f9be634a8d3f746eec51f092fed8abfc1151ac2d456de83c23c26aa484afcaa401a802c455eb48bd99b11768ca4cc551ebfa89236855bdedce10036cb03e36f8701b56f6c5e11185724873111f1fb4477898e5cedbbdf7647cabf2e0e71ba88e3cb411696d911f899b157238301a3ae483b84e8cf1b7117b0f695f00111ea950f212ae0aa94f5c0ad287cb7f8a16368f60dd04cc835223591f3deb41795d69400493c98bf5b0fa031ac9701c52c76505629cdcbb515856c282837b82d1962635f8c557b6f7a6ac515aac6dc4ee8fe17bef694640c89857ab07f96e5b45af146796ab3d3c801378058f5b154a15ebb142b58e557abd197298e5474134ae82dd4fd2d3948d79be7c519b00a8aafaf8a7e1123b281dced9b181265f7d6f4c36b2509fa273e3a611e0342512bf3c42ae15489b65d090e389795976bf16e5da7357e24f5213f928ccd7c36a3edd6c7631804b41735b2 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert540 : PLift (PrimeWitness 540) :=
  ⟨testTri_ok 540 3259 38 0x341e321ded3affd1ef3b2e9a58f4ff58e9bbdbba906f4815db3cfdecaefed1c21bf6540d94ba603c8cf512099bce09845b27028a5135faf03b2902ec78a98d0aed26cfb07ace873204ef6aea8b4c8f138b7babb340124b524e6360ca422f94aac0f97de02efeb3881a573e7691a5f12fe2e8831e0cca025845af1a8c51c088213be33c610d0a4ef98210e47f4d67822a515f927a136983dab07190c0cd7d223f53a9a207034b91d44960cb84783e360d96a429d3893f3a8bc68a7c0254afdeccf9c3e6b5359a2e1d82612e4cf352d39e4e44421a1e637a695cd332fa62ea70b926e02f96b1e902b5c0a9d22adfb0165ff281e81dacbcf5c416fc07d367f7ff977568a02c83ec232f8ede86e81b75be0606b184f4b611fce4813c7e8b55376bc7851e68b6595b5ed51da2a7835650f84706bc75fec929d6c6de9b23c1d0140b3e9bc6e4863f3365dde6dac6fba1e0989d5cac3e53802ba707863b1572f317e4b5bba1b8f936d68b55ff372477c97df1d41de715d99d27bb689a33ccdc2ab9038cf781b43ac7eb7cbe19b190ae0f9ad93ebd92c3a3f0f9b6159dd10f499efd0d9575ae9e9f5b921e1aff33d0c2acb54c93eaca369e304e75170d7adddc3ae7ef13685a31c697cc3ecdafd51138544007e3fd7d79e470d6c8258e39d001dfb6123580ea45a1974ff498acecbe99fab359901657b7360942eb4ece58a05def2f2cf5a93ea493f599942651e0506e8fe25802c9926f1125e9be56a00b5320196f22c23b1541859308a147bd760960bc45c10ae631c54e41f1ab1f6c9696ae55689c3f11313ed754045ba885ec8e238de169bd865348e9a074859587516e8bee425d27acf8d95adc9d7929492e187e7bb7ad5a39482e222eddc4b20d29f43fc9ea52b05fb864fe81ba7b3c1c29f8159815a9da8bec3a47243b875c5109414a8bdd09675468d4a4d4bbc4503f8f16557a77aaea2681a0e8fadc80e5623baa2e3c4a1de3d2b148be4dd75f0bef42e929286e2702834fdd5c5b60569f91734a341f0e566141044685704cbb9d8a844e8a3017703a026eed301bc28b2a15261c01e0df1341ce956df74faba11795583b8ee77ea87065e3532d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert542 : PLift (PrimeWitness 542) :=
  ⟨testTri_ok 542 433 32 0x1e3d0291c3ba9178a35b8f073cfa29baffc1e9993a0da7e26a7bfe4e024780cd4558ae5001ca9f1f0e308be86f625c0e99a47ed514186aadf7edc4ac6bb6c95bd8e9bd320db7958b3fe9228129f8f3e879ff2291bfcfb739feaa3a5029b4930cff210195cff28a445975771ab2fa0c5eb5fa3acceba2d7f1265d387df13a5dc960f722eafa88583903247973b53b0b57bec4b535e559f470d8bf17ccf052ff559e438283b25a175bf33c614b90cc95ed15d4cc7903875ffbaad0006d928f86483d4a86c3fd952bb0d378181b20a0660ad81c94b479c829cef62e1dcfcbdb0b5c016455214e1bb65d6a83787f661b1b8e93bc6815687e439d3eee16be9c43798a85b6c42589a3d43cc1969eeba9ff47d7436f596d4313e9f7fc5b10dce6ea7509259a7c134b76d0981c11a83dfc9d4065d34e8f8915daf6642711a5b8205c6dd4a0969144566ab231aa5b633530b5b3e2d66c82c67b7ca43289f960f385ba29d36d40e5733228d37cb6dd9d88e3632b1f7b6decca8743b90a6e5040852cf8bead8abfe4389387dc8e55a79dbcbe7caa42e550abb362b766a56c9ca5861d60e45af3d5ac783609665896b8d084172f03b6e39052f712a637379dc374586f650063820e6a407c9e923f1ca1ad78d162544f26bd0257a6277676e6aa3949de5fb3e08556436de164c69888f4288dc3661afcc326679e4686f23554e8ce0aeaeb27bc73e376d29997dfd24480b43b9c5c563439d6a4eb392856812ac1731a301fcf253d109c3136a7fc64a34247897e90617f5bed8891b9806d89f5e037942c429370c5d2f11909bc4a0606baf1344fe9d0f0bb (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert543 : PLift (PrimeWitness 543) :=
  ⟨testTri_ok 543 2371 37 0x7005305d3ee33b22d83b8f527b5c1c3454278af048b8eee0314e49a527564a30db087966c0e3324e09f510810523e4555cae83da0bf2b13883b33caf48349eacda5d24c9dbd9037ed08fef98c33ad0db9bc86ff6e1a82beac42afe0c2d7ce7d5cddbbcd3944c743a91a2a07b04c232e34cd6d3612dadb68d3ca6c6fe22d2571f5c700bc6dbcf8aa7e0686ab525b20112abf924ce0f6bc197798a95daf8f09f601a36f94e534424f847f304b1b2781bb130b4811e08e0938da7da123a8366b6a28f1871ac5e213a7bfd2255db211e6a5d9c43167b73f254deedda069eb1873fb5f63910551af3000b9c333ef45411cdbeca9964aae982645ef04fb40892debeb311599a3b066485e675458b73d59a4a6e288133af169a15770cc03a5df43d0427d91a2e0983c411981ff5c52c5e4036023bab11177ba0a21b8afe16bde1ee9ff557e41e6f0a605d9115ca1ce5a5b24bf909b35553b0608d40cc3293b5d91b722f02f4e36615103e0af3b47f26c2038746d941931843fd7d2e748fc7e0f416784de1f0202e90f4f425d0a182fb690db6593a34f9bcddd4f81cd63ea0a4b8a51e1ded27f2586e2bd2f44d7f504fa4563b892f9d58c542036270c9cdb5f40ab2c3146adf9f150f65e7783c426add70765cd300add1c5e7b03bd5315c23ad9714e7f57b5ae3e065c1a1c4cd90054214ea19c8f1f07735a777de680b1c8913ddeb9989d93be1d4f4693a5e00818f7c4c3e103b882c18cccf01a78cd70ff410029295245cffbf859087c57c9185bbcf4e19b5db18ea2d76d1ef132a27f63bf62a8ac742bcddf059a855d7557f4bccbb589a11f5156a4f3d592a854aa493e137cfcd308255eab3b3b7a4ad5425728cb2e3ed6e61630f51a64b855b0d4abd60c455d5a85cd30287392d9363c0e1fbb2d4692ce97c9d911e6a76af30da7a65102235b40bbcbe5b8b6d7d9d7b10b0b3a49d18a5cda847900f558b0caddbf906ff9daba857f46d767d6f6dfc71fd346dd736ba7f7f9bca06a5f2873cb558b480639e5948cf61af35e72c4e663bc3cad074c86ea06fdfc4abf9b0ee7ce605c0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert544 : PLift (PrimeWitness 544) :=
  ⟨testTri_ok 544 3623 38 0x356fbc6c28f99a7424666b6773a7c8ea46554d9020e6a657d331a19ddc047c85882afb3eca2a34f3f59daa917ba69747fc1d7848fafa616652d71d2f2b93f76bbefc084df364a012e5186af13465becb3ae9e6ffbafadc0a8e56e918236809da6df8f1a2d4fd4e236e99411213786dfde789aa6bf1a96b10be15ffd420cfb582c1785137a4e574f8fc003e8531e065ef9b807255583a3b0a5a4ced91200f6a0ce3d35eed6c5e87dadc751ccde2901cbd0c0e35deeef06864b9677ee0775c36e93a159770d4bf134027f91de87220f431f27561a689f60666d81bf7395fc553a473f21581fbf9f52a8b672fae163e437cf481d3d75c663fa12d4fbb1a92869287a4b411f6afe046fcf5d25911a8af74aeca003d8b2c24c92dcaace26309aa7dd1280179eab91f60475fc2303ae26a850363af0cf9e80e7ebaf2cd4de5e85afd9834b07f752b5f0e06e4d66ded8258bf94eba4b7baf82692724fbc1a6bc1b21b8a188ef61bd552b10c855dad28dbdb2dd8cd97880cce192070b53466d90a8451c02d22d66eb8759b26e6a924f5eb28acd57f113d39e1b4ee237364dec9159645bf3c3b5c64bfb3ed35839f6b7feb34ce0791915ae94464638f897f18465d49f8f531554f177abc5aa54253161050fc2db0c1aa433c82961a4965d18f061e084dbf97ec85efca44810ef8f5d7ee8228566b8029c037a8936060682699ac6ffa2b0b86129564cd7d319d4bcb9b8748d9a5890a676d0c5709655c3637ac7c64cb5f4ab8385199e24dfaf35374cf3bc509e27a8753622dfef3848a5b1735d97fa094af2e72352206bceca13157ff2b139c1cd60a4640faff120df8c7b7ec1e212860b941a05adf364f6dc394c1f1bb244782ef61718374aa56f39902d62a57084f5ed6ff4d8be776e39fa27250a1179cd27ae8c08a904bc416b1e9659c36ef09a761311d86e7ea53c3148b67e0692f45890b02722d4a1e006313ed32a8f0780eeb92c831d1c13fa9be55f7fb8c4648224b4e6802338d4cef27931da5c892799a4505f06fd2d226b794d402c432ae422548f00dc05b6fdfaa60a5a7697c7322903b464627795f2b5730113f87bcbae013d7b4f0cced35fa0396f0634b9fab704e92def4bfa0b81a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert545 : PLift (PrimeWitness 545) :=
  ⟨testTri_ok 545 1697 36 0x3203efa486220f8e482ea58f069027f7961c3dbf0c8c8608d149f217953168e2b7452352ab2f6cc127b97b6ceb04b391dd0cb1ba330490653141d784f9ec581d8fc9dedd2a27dd248920d9c98ef90a47178e552979e46f06be9cbb30c316b6335b02fcd7769c7beac0eb1e708efa3d19a50c3373eeb4abe5526c416e3fc7950ca761edf33b1f0d392b645b348ab8e1e5fc465ba693f64a8f1a08f8b43a6a6c2c0f73c8205052b505bc64ef05349e81337fc2c7f92bc652c72699096de08326429516e9abd5d6a7eba6a75f4d13871ed4e558fd9fcf17311b728875fcd4116876bd9f0c57a87793cd78022f5c77b8b037b9624039624ea4d82fa3f2fab3b3501e15fa95a04285ebe0e967111e4d3c570adea2ed04637d9784c8561c1e3c863aef6419ea127b22cd8d16a97025c0fcef5f9c2ad363e44dcd9ebb897a33d0dfeed0e7db60cd9c9e98bf3c28af9adab07688eaa412ce69d3be8e737ee5338244083a11dfeb3af4b8cfaecd945bb9017c6aeca0da6f7e4d85bf2c90d3314e88661f266b717062cef11e0c4bf2f61ac7378879473573d38abaad07535ebc196ab68895ece669aa1aa9fbf5694b8716072b8253b9bebd6b89084485e0ae929637e608cae812b987eea17af9ab1fb8fdb8d6a63556ac33ea300c2b357992083785fb3590eb6bea53aff4278c16a2be62264bba33e31d9f70126ecb3a8c0726ebab316a58dbac736ad5d15af178bbc7f4947a4f63ff62fb09f5cdc6808ebb6336f9d9845ad19ec046110100d513f4ae1c0b22765fe8a4db61b996e63a6620d039af909a328c7b6a6d50234fe341693f068d4b83f69963e676a4cb7961629958a85318aa9794d7569e83aa740b7e9b899de2a7b37b621d279973985104466f50eb1be26c6521e364bafd9bddafda36956443b93805e40569ae9cde64fd2f61bf39d44df62ed2e0bcdf4d59f2c037e7b90df562fa38663edc2c415ce9f08d071fd9b1f8efb898477a731042d7bc4bfa05633fd58cbaa354edf5c4f68fe6ef3350 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert546 : PLift (PrimeWitness 546) :=
  ⟨testTri_ok 546 383 31 0x19633dcf973a337910e3570c80028aa8f45839237daa9a107cab47d36695665e7ec54b9dbba84a1beb221865ce7649ea2594b2d3abd47331ca4b687f8be672b11e15889a8c213189926dc1e57315cad40d6dec87732d6176008b655cc5767092743f29bdd2ac87284368439b96d99915eaf2ee9666a2537d2e27fedab3ec5c33281be6c5aff839312052f52137e4dc7356e1619d7ad38bad68f6f51759da449d14b08ceefbeecda2de734e63190f4150be4a9f8592f0c178771d92015f82dc834c404df699c0c6a6b7dbfdb158e6b96cd90885c50305ee04c22360a1adcc2b51d7fbfdf2d31d7d06f0b82c63d2d0b71cf1a6409f49e54dcafc7d676f086343b0bb59497af41262493c9ffe6860773e142c29a6b46c23da8fca7d3dc0fcd31fb2d7a926dbb61bfd98a52bfcdf9cc278d7169ba22e0030980c98cf99397e848f5f9fc8975d276e371cceda17b1a7acda07bc3df5a44cd635cc6f1d4219539f9b68e531da97ee5c70a07ba79e91d960b17bef43e0d765e3caa9f2536a1211c700f54a4670e0a3d3db8745a6dccf57e41bc59f7ad1c76f53f5e84f2928eb6b5aa67409b62f7ef2e16052b4656722d01f84d90891c484620b53c2ed863dcd0c7cfb461f2adb8dd26f2f6abbe6af867bd20e2525afc2758b9a258b908c33fddebce0208746d2deb0d45eb9a8eb2d134aae51600b3664a05cde90b9b558f62b749687d5afdaa07aa644aabfd1132638f3529c1effe516a7ccf7f1380463459d8b5ccaa2f0a647796ea475c28e78b7bcbf7dd9ab980de935a4dd29b61c281fce89e200f3781e3f6186abaed25536 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert548 : PLift (PrimeWitness 548) :=
  ⟨testTri_ok 548 547 32 0xe29ac271fd588378b461193bd00fd5c01f22494263368efb4a761fcbf7e428717e95151e5083740635f7eb3992dd2656554aadb176d6a5be9e598311460abc49eb55b6ac7d5d9dce4b9425cc12ed9acebe7f82fb5210529bd014ebaa0245c2cd0ddc9935bfa233ca9cf760ee1d4ae54917913f153ed678372f15ccad0bbb7f9cf266f498821adec17a36cb040a957ea3df4e450068930122e4b20633de5b482d18ca2d3e95fc885d8947013899379af8837ca796adea60d085d3b0e191462d881248b43a1745816997ff163947757834bd20280b68d793011cf8e4df0cbad393323a9e40be02949c14a7e001197511656b46b8e2f478e5e373d48146ac1a326a4df96e79b2bfcfcd7f5cc14619cc7053c5a2aea30a5ca6d526d44da25c07e019152b3e877290e6814fd40021beacab4153463744b14ef27e96e2a7c4d61970f9b59622659d3f8affbfb12dcb3ace53f215c820cc09fd6b5b0c8dbb9ea1220685b3e4f0574b013321954b270cc2afb38d0516de146e4d03b790b8def2d19c7cca3cac348eae9a956bae7454baaf37f895b1f3626f8b74c244457074034c4ac8e6a2838f24214dff8fbace164c6f9eb2e8bfae0061912340b81139ec5f54f20b0f51377b58a9f191628bcc8dfb9787f8451cfdf69e24ce48cd88a29de69906f5b48f0885392a9b62db2d2d4b8ad08ccbd2dff119eb40523e4da3dbd7b5eed5d31db47ef75b6c8698a28323baa4e9db5ae1aba26db5964c8181e7b7a064999737f39c2ce11601d0215b8672990e58b4e65e62b8dea8eda41ec125800553a6a23daaaf2ac8b605b87cc274add8608605565182b46d2729c8f86015ea4414c3514bf6c8dc7723341cb6e10960f9ed0e3b33 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert549 : PLift (PrimeWitness 549) :=
  ⟨testTri_ok 549 8837 40 0x68cdbb5f359c0cd028b3e0eac059c3acacaad300c0cc904b1ac8751ff4193a787a193532264147ee2579327a0de74b7cb94e7824bf0c75561133dedd63260bf2d8e6bb57cea6cdb95cf3fab3b8817809427de70b2a90a43b480b776c2fc9a79b28e03fd9812597c7608e172df63e5e82f1b4f5645a8c8d2820e33c4891b87b2952ca443d9d0daaf6406d337fd90f5d7e26838b9a43414501f3214f65c8383c4a1490a0d85c1bae6bba5ae5132dd558ae6283eb124a03d927d13faeca1d8e429a8392b641138566eb1c627d2125538a02f953e5f222de56f04f158a34e728e205a281d89eea17e0d45a6c6ad32d48f2729059018a16f515de4d1247b67bc545880e4c5f1b91b768123ac1bac7097d95459fa7a189bdb91184084e22d4a39c022db5d75a47bbbe207ba595712acfd2bbc89da1805e4bbaa4dd7b79e3dbf290de683aa3f43fead02e1a5f4c32a6843f96d0dea4be41d99901806857103cbe54527e8f493b519759b01238ad07c52030e2e4532e2ca3d585102f5f6160a775e00ab7f77f566500509ff89d1a1351bff9cfce05a301ffb1413c8befbd3ad27e001fefd78690581e8ac26a80d04c81ea2d8002b3d1ab2b0e937ff0882cc2f0b5c04015ae4e000eec07e180b06c3fd463cdd3b903b780f53305565d25a5087b64fe75de38154ee16ed88b486097030e1e8faadf4066d6c58f00cef2687f6d6fbaf11eeb141de08e033282824e300d51db2b0e4a0cfb448f00696611c528f6b89bae653f8263845ad3481c3cf49ae36aee9e4b3df5fa225a3bd8fd60f097c55aa2e2958fe7bf2bacdad5c74ada2b23418c9b40642500b3b73a31d5f7daa2b6c5a99c4805ce624593323c2bb95e9bf0453c721c39a8838caf261803f8e0d5329232786fda3ee6dc40d428eb6c9da844fded07b5013f839806c946d662ade3d3fdea4061dcfe86451983066fd2e46560897a7148e3e26787e7a6f807174a2ecb4c9aabeed034ad065723794e793600a0cd47a871d343011d4dad6603c499db07f303ab3ebdd5d19b17f763f399e6a30f08c75635ff70a4c6ce8537646081532db48b08b970a6a528f5c39b61a51c5a06ba9753c084715edf7424313f6bcc1752f10abd57a9ac6fc6b1c0a40154948d5743e36cf1e58cf9069a2c2b180d96435695503d6338f864687a0464d4837a4ed566676b026ad4ad1c89f2e03cf8666cfce809592c307b95b6769709ce62ef9b58e0f83b23122e87a5fabd34af73185810fa2da13d0c0de6ae3 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert550 : PLift (PrimeWitness 550) :=
  ⟨testTri_ok 550 6997 40 0x1147538e0dcaa249baddfe0b62dd834317bf03577b08f864c6d580e348c2aee1529678d417650071f598943435a9fee30f044e2b2f4acbcced0a3b85d3fa47c8452029d2b9a5f7cd912e643228c00539b7cffd7a37bbb68d03d97aa264f9de8692b5066bd1a2bd7480e042aed632777a2e0e04244cb05411985c917d0fb4e5a1af03f87048d83950bde32abbf1c4352dffe66778db143937e1696960c3c97cfc500068a1df09b1f8d6e992d393b8c9b4cdea5018851915a19c47c623cee2f9cd1d8f8de8b59afca7e900c6d09707a8f6a0471771cfce38fc7c85b410e1c1dbfd4880162d8b30d60ba30820774a85e3d15d2f0d5c0305302f789f7d63a25d439ecd7c8b7121f1c4169e7465ca7003819c1bd72bf54e216d53799ddf1adf7a51a1a1c154b3f123cd4827e06ad31d94d5a802ef6dbb07c1b299ef2c6ae9795fd8dfb7e9ed4d318730838c8101745490ad3cf4e22bec15ddcfeaf2b9be7777758e44984c01da7610cd922b5994e123d1e916ff52e140e0beb4cdbad8eefb02cc31138a10077b889d56d5f836c7d02953f0c764c6797fb65a2bb1595743baaaf7b01c1bf44d92e24b9d3c23356db0e7713fdae76f898950c6e12f6a6783a4d288a2a3e09089cc819f467cfa220bf74abfa78cfd37d6ed3d4d3415a2788a63d0daa95d9ca63ae46ff56cd4eadeac7bfd9493affab7080270e9e022fa227c5746c16936b66c7406eff40d19690aaf2257b454a1cb3799b17ff86703e9095037cbda5e27c9c9f94628e0673bbee2d676f335e93def8bfd4ea1f893bd65eb4abb55c7b7651beca838a0c44c48337bd1b47555d02d8e37289e6981b778b0b5858e93255383276cf8f7866dee26fbf01b5fbbc20634eeb24d8de206bfc91b3c11e228b601e1676fd02211b4b58f732517d2ecfcd65b4dcf762f94cf16ee249a6eb10a632a4f736e75516b8718993aaeac8754a4f31a9f3517ca509fae98f43651f4c4e4f99196f36836bc975286474fec724df017c3758472237f4283e4534443fcee969899e691adbe20c9752ced31abb4e100b3508595800a9bdfaf687bab1060fd5c8d0f92b5a901989570e0b3e3eb11bde8cf559990719c86dc3fe32ce497543716fab47b6e142b912ea3d6023e303b942c46cd805174e1cc5533396e3dec3f2a4142a3dcd25c714e41de7d0ed38fc891a77ee99c2be9e87ac1a0b6a1c71d8f19f802b53b7d3bbee1bfa297315946428624 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert551 : PLift (PrimeWitness 551) :=
  ⟨testTri_ok 551 7753 40 0x3b630b8aa3400acd0eb39849dc22f8e544a95b1ddc67ba4135b7389ee94d6cdb2a0a8a3fe98cade290921e4c162c1c31d282058f83d890c674dd0a808e5fa0b889d3b8254e8cd689f1e0ebd48307ad81d664346b811d8a1c347d00de13b0af18a80e3d7fa6a4761da783103c5bbba08cde0ef3e8b47b0af752d572d8fa0d740d3b894c02f60984ca919fcc3fb470c5e76e709860532f4f181ad2fec7696e126dca2d687866cc985c05527e0a7ba31df544e85faa9a579d82a9657d629e6de744884cf6d7f1c561cd253db75b500fef486ddd4e74e57954580b21b8cb23bbe00aef29e5599e9788455c423ca2223972de6ee4e05388e8cca7d7c26fa5b576816e2a92da7640001b0e2587890b10559a30bccee686d5534edc63fba1196a6c8f86fdec619dd31980d30f34f884f36de6501d9b26b086b8b697586beb1b9a84eacb207ce1637358c91f8b9441625216e8ee78041b539eabfefda0edde4e9455520efaee0b2f36a5928afb28ac40721e3022a79bcddebe5633c1c23c7d95087c7132ccd56fc9727ed8722ea2fe474aaa9bea8b39a4efb754b3d16e0e9711e8c18a3eb6f81975ea9249b6f08b809da4cf5373d8edeaefde9766efa3996a9ef81306feea910b0832f19356943537727597fb6f8a10f6946a76dbf90a99159897b19cd7a39cbbc20517dbc04c164f9026f890fe209d0b3e24e63a42acb488afe11c811d027e778bd68ad9221cfbc8f595a807eee56897c5ad553c73ac902a8acfedd25ea3f95eb49a55055a1580dfd0402111644d1bb5e26a6654aa084b48bf1e7bb09e5897a6658a77fd778dc960935163e6e830b0c60a5f375f03679edf89730c7fe4072559110a282f8ad7b9c0252ff65310f40997069fe85fa6bcbdcf395a39299ec59e8bff9c670d83956d46884ecd9a1449a556dc03611b2ade7991943bd27ece6ea24d21af742b9ba8ba2c4d477fa973ccbc246444083ac1a04dc28ba12a58440940a9075b5d629198035b98dca413e2e4ddb3939b3fb3e46ca16793f52aa9bfdd8db69eb9b4e4f99d49ba6af631d45b72b91c6033867eb4b8bf48a55db7b9e3c1b636572c47e953820da1986fa349af9bd66cfcbbc7e6c8fcda52fec450dabf9b9115e1e54124470ff8ff84c417346965fc7a83caf80f7a255f86ade4a58925dda52271985e64f014dc64a4600f5d5e35e5ad6589ed44a5927a3121a2b04b9a9eb9eea6f59ccac5e2f8a1a6c2a2ea7d0fe552d73bc59d0421fa (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert552 : PLift (PrimeWitness 552) :=
  ⟨testTri_ok 552 7723 40 0xd1e7a2ad3b3ad39583c9b8fef0a605bc5787d3d037045b7e1cf1b065ea40405f9315366f98767f5bb234f1276e1d268adfb63ff239dbeaed8505052da9efcc196a99f6837c365d64e68e71328de6baf60da708808f2a19f1b5a70fd729b9d1c512573d6b2204b4b71c74431914096d490ee7f82dc044cad87be6ddbeda7ef9790711f5cae6f9e17fa1cef1022bfa22ff65952b1dfd91cdc9f1213967e166962a13949bad1610a4e78e00166de4a39a8b4bd739eaccef5ce65870abf21000bb573f48d4942ecb1d22e625b7e799614dbf946b1612d987d68036b20f6c9154b9fa90804087dab884e3aba0a1af76290872f2d18ba08e745a23626f7fca6fb65335b04e68a322f46f8a8ea910bdac8a0cce89b2f13267cfaf40f90ff4bcb9e1f519f548bd9f1be4457031f673b965bb1329314da2bf5d0bada7eaf8480b917b06b1b4b506f4d280f004f09867ca659c3da4d318d9db57115b020857b953190d0012143eca486414609a57c25742d7fc3eb01f1a8cb68e41398b560491a865ccba0634d3fa0a252a29e4abd1116c9562776a65938479cb1ee5b6ae1248936d92c31de94738fc527d6b6661444844d66becfb01b316b2163f712e0786b3257331f8f85d6324aa12b24ef81d0ea5ccfed8902d145018a9267f4b5029208ae28251ce84fb2e0d8b1f934301ea084c2373415255b94ee95612b6483db27a317e103c0ddd02ceefbd4063a360a04462d9cf355bce1a580e8d2dd0c1482927994490c0b130c75360ad392d2a346569f535ee9084cad4116a031e1165f44a0ae97e6728429401f17edce2eca8acd227453c29a2ab6202929079de74abf046cc1bec00a830f8f65951679d9f07cb84057fd73e5d7ca3e88b28d887f3d236b28df987f61031347b7691991a2e4e78d95ccb4aa55bf499d65dba799adc1927b98bc2c06ed89d952078b2d82cf04cd4261eeeabc85df1674a7f16f0b0f8549d4e637789477040ce2e172521022d9b4e873db9a4bc09fa4d3b642ea0d619253eb4ef50be8169b755aab0fd427bb2f4cedbc0f35f2aa0fe21550d5797898b83fff3d60e0ebb6b573445e80aefeafb14bf5df728c395ace6286f990dc451436d889969d54b6c2b133cadc67e951e8b938dd53491d1b6100ab0efd43fbcadcbc554a1ca1faae63d260f74dbd1a3641b4f4cc0898c1c42abae9e6ad96ec1b9a5466ec405afc73fef9c840a608319dacf499241b8b40493af35c529839dce4b17898c20ef65 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert553 : PLift (PrimeWitness 553) :=
  ⟨testTri_ok 553 6359 39 0x3f7c6275fd52651941d28549f8a3bf96b3e820867f61215e41baeb0a448bac60273f2b9d6dc621d15765626ee9eeefb628b4664b668ae9a7108402ae9c6b45037aa84784fa9a8cea98185379ba2645fe703a762d53d86b3e16be7b5f712c7631a4722e1a1f1b388052282c259ad53c8d2a59fce3b829449b6ff7b25c1c586830c0ac6875f4d6e7cabc937f5852312a7def52b418d2996a6de273151f3aeb4ba1075a932fe75639bddc189edda2dbb32b901a545f40f943e9228c034abfb43397be97411191822aa1b5bf610403bba543d7211103d611264fdb5ba5b690485c3b55a7baf61276c69f8af72b07d64192d8b16d671f7eb7d5b8c7678fb33b56f7cf244bd413d64da52f95f75ff8415077e2e182934de60a850c7e79375681d1e42af4b0e098fe0d8c21fac1e5bb0878b40a007af222a0ca5c3948b553cd5e773719ce58138efa4c43789e481ab61758ac1ba7ad9e43dc1689dde93663f73b184e3987b38a5c1b601eedc05e6a7ea1dd44fd83e8f1689a29709acc4fc2d40595109656f049b2b9e35aa3d6f622998d74f53fd37cfe4344a5b382b67c00a9a683ccdbecf526355de652fdb8bd96b7ee6e0ddb0ec331345634266ed66cebe025b1ff2e322bb884871298d8fd0d04e9b5b9b8edb22b04d99a74a8bf3ecca7a38ca32c4b518f3e63b2c64901f365ef29cb6e97b208b4b9f13449f3f8e041d849336deec34074bd9b7126acb19e22053c223721c18128467c7dd0e54fca4651534c8ab4d81c7d1da0aab4ac7edb13595a0a15aaf8032da2df07b4207f04b47fabcbf20ea2759b473c8fb9dfe5f81e521b0da4d17dc0d4c3d6b8120379446feea00feedc394046924805a8a5bbf7229e201b5d2b7e6bb57ded677db910625c9af396fe4f1fc0491a306b3ff27560620285ee8992c8008596fd01897df78a1040ddfae63037cfc126c2d158774b943f20481087d53c3a68f91acb291affb41b519564086b7834165555a46c7dae5d6a4f7cdfe742045eff1d62a15817d906d5fba34f23665cd9477bc6fee54325745ff255dc482e6ed4edec478bdbc21a3bd89a2d7f4b3d90018522e7334fef6b2ae7310bb7ac59bf55b7591f94d98fba5e116eb73ee6881a7498f1d0b87540f6a29ce0f7d0900754eff41aea930a292696889b068d34ce1e78fcd7ab3447c25df8d5184e793736bb3757f5cb98feb5df477e99d9d6539fa9355f35069216f9b8214 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert554 : PLift (PrimeWitness 554) :=
  ⟨testTri_ok 554 7877 40 0x163b194c32432ce2c850e26164c267a506de547325f2f46214e4c2b0b02984a102155eef7fe53882ed4559cda9b6d908ada4114a3ef05652f08d2733cbbeaeddbfb3643b7d6dc2dba1db48991bfbc9a47bf3038ca2377364d520737bbeec60a389a2b5f061421e98bdb88e74004fdf7d36ee6feb184a32e0cf1ef3cb3e330d5e6ddfdb8d7893ee2d8f8c09c7aeb432c8c92baa6f6d219aed45e7e0e73aae5c94ce37602a8b537bf8d54bea8a1dd47c6894d9360c6487be4f84caa4a419a763b58e267a7772d500ce7ac7149e083475a6054eee8d114416b4cda4e64d4fe3d58a9626d76e2d7643f96acb5de63959273af493d7bf579b96c4d3d2fff65c0fd2ab6b1911459c9ac8b552dfb94431844ef50efbdf8436ee11dbf29e1a71fe5510a5895db5004275b6548274c7bb0a189519f4d383ac747eb17cd563ce7095144e27c996bb60181eb094fc98fe05dc1a8c23caaac4954a00e1dc4d656e71213c2c3655fc9dfc64d3a4f52e6625a84397e1b2c43c75c8c6e806d6d797d2985f82a0f10cc6f9008d6b51c76c34355b9f1a681cc2d380e9179239efb914892ef3415e53b0c4990793fb5e3ec2e9d945cdcf2ea208f95874d63d8e0b73852fbd10b1f37891ec6401337996303ddc2f396e5eec3fa34c55ceee74daf260a2ccf2b4dd467af6ec1ba39a4d596c43838cc6ab2ff0c9c1168dd22840f2db5012b2b9985bdd0949162858c270b54aa3cd250b86ac7ddc60474abb6147d435ba325a40d2b1c4c954a06e1126445c2e81a56d76b9c95cf6a6a0aa3249f0db3908adf4b744e2de5b6963ff91b10403540daafbea2935e2cece193e66db4d781c932a008a134372a7e16356273a700d4f002f0d1f6185ef6f20f44f75f311250f44ad2ecceb80724cb35a4b2814c1651fd996c4f6d796581e3bf18f2c6b4c69652f4f06525474d75a2739355319a061c88b822257a6e9b39210929b690822666b973fdb6e168f348b2f99ff3c0af228b9e0aababdb3fe14056cb24e41f76ad5149bb0beb99cb1bdfa1ff229ac951478be08d0a6ab7f72db024fa8f698a949b884366b886e89cf842cd1ff997f7af96c83a13b076ef605037fc8028336c106746e5e27c546871c7ddf1baf4e1647de9b6c559cfe3bf98fc9cae05de81c338e63b874d9cbd1044692ca8ca3ddb1de5516acca08e11fbda616265cfe86d21dd99fa3a7a03de9fa8f24c373472ba00ef88ededb33d1307a754ee51e91f896b65ab201284480c285bb6e0ff (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert555 : PLift (PrimeWitness 555) :=
  ⟨testTri_ok 555 7457 40 0x658d02d0a21398816457d9bbf3cf9a691289a38c07cd06180ef61c483e6e2f75ae6baa6a34664c85b2bd3db70cf357c6c05ab9947196cf4481e3c154d4ea219c077e91baf36c507d71c4f6cd26773dee6fd6369076cb8bc3ce98214d6d0f58a289679d347081bbaf220cc45e5f7d3c68ba9b47dac7ae109a30b869754824a12bb71523544cca2de01545b358293e514d7e3ffb31a744ef3ad68a9be9f96288e1ecb5d81e0e6ec4f70c43533fd4cc26383ef6ff02909e95a6abd96fea279f2f208ad0ba9c2a0c19032f5711bbc809aa4485c316459c8140194906eeb0aba2ec886cb513e6cf3e246ad26eafdfdc087fc43092cc17706e77c136374d245f1f232acae771a3b01dd403e6a58cbfb792b46da87f0ad631ffa0e95a6d33f85491adb0f781998ebce31dbc5e6326e101d1ed0d77456302876839bf60cdd6b8a89cbadaada54e1ee571db3ed281a5abf7db3c0ee030aa3379e4ce03fcfbffe7d02fdc0b1e279664ffabc1aa6fec053daf4d6aa27774eb4ad03fad00c40068c1c395ac3c791c46030cca49368e24991aa2200a799d5b65537b2f07d852e51313d02bdf1ba5d2593b2b38868645be2850cb61b5c8b178dae1b6a3625f866b4f115b65f83a48ab7eac103bad5129d7bf74ed1b93de9b9943204e37ecf68a63d61422329da95a0a0e36a008be011c24b63244551ca56fcfac40c369354124312e7051e26aadf8fb0aa98d1191be514052e0a34f90a469951c0585a517ab648125631d580da79d85a6ae1327c2f6e46e52b9a3c22de3d3671fdb40e87983faf2b922421097ce23eebece9f96de25fb109576dbc5c249ac19d26296e9a9f0814bd7087dbe1c5ddc8882bea24b510256af3129b82789df14feba2937956886284e07a280c8a2aace8f9c1b962c594f40bc3fb34758c14ade575e372d82a30e882b3ab56e2c9dd035a3b7de9e4200e8b8386902b83a9f63ede4e690168bc1857ad3014376a86a138650f01e28a35a35f0d5603a8944ec64691de5ea096fff26d54c29235a7c7b0327d9bdcdd74eed271cc487d558f5165fdcfd6336998f91341e6e9b3e8e1ea74ccf410ea9ad408568ef755a9d9097253d2525492a5d4e471fddb2d033c44e9c2cb96828fb4962fc6ce93ce5c0952d21b832e7610a79aeb214f1592f403715bd9f3e56b1fa097b7d7689cc007b55f69b108a113035bb032533ecf7283fe59b4468b22fae6ed072ebfe6ebd2e5e08f3bd0928deb5d210c7c929480efbe96 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert556 : PLift (PrimeWitness 556) :=
  ⟨testTri_ok 556 2377 37 0x62a544938f8add6bfd23a208e754edea4e6919dfddf06a6552368e835220b689a253bb034d46619d6b74b4c7503a65fd985aece591f14f103c4b1bb561c259a181e65ec72450b9b801daa7787d1c3ea094b96b12a6ea5b8746538025a57031cbd6a3895ac2534ed5d774977d6e487acf517ed9fa583bb1432f351f8906f868e7f7ce607d5ea91ca9b13563f504c055fc4e4c287e418063a916e928694b14f5ab83e06937100d439f2a496debd352782ac72bc008380b08d81ce50a6d7456cc4156fb109e1ae4f61b667a413ef6d990417affedceb491d5a1b5dc48a130e2d5dd342aebf448431d1d582f74ad5891980113e40d2cdc3038ca04fd79e60f02cc5cf8a3163f3fab833e7533f6fabe3d3814755b64d5fdde677d92459332d468578f5888b6605a064fed6e6d5c962e4dc26253147102bbb70c2ec45c12a14c9261553fbee9bbed4a7238936e51458515406799304fd192892cdeb0bc1ea46ba16aa3377d13dad77f83d82f7d68f9128825810ba8d65579e6f02214c6e4481cbab31f7c357dedc5402173aca46d252fd10837a0907bdfe9129a2a00d55a0957f30fe4bd5a51e35a050c6a5d989bc33282f1d72e87a1bbc7998c928e75e8cc0d7fc011ef9f6d73b68829eea76c9d77ab24151d0e16d94f28f4098788737e8780470c88d868797715f9811943296a09892227d8a734993ff353045307d57c2d45a92125364ba756ee0be17cdc2653118a1d874e035c7b52f2e07a4b2e38a31ce4058f3849faf43b54f3cd2341d21fbe9e265e9224e03753ca686d9845f389a66f9cfecb0d295409cd231f537dd60fe6d1a771196ad5746ffd1dc4dcab7473685fa058a0de95af6683fe7ad379dc1e2a7016809000097bb91d1bfb5a0f4f8783dc8ca2b768c84950a6a761cc4d6d19e36adbe45cf23816f5a97bb99e0d34fd28ffc0dc4802862edddefbd86061b1fe2b19108164b40292387e37d1c5b8ff9665c45387116dbade867ef831073c7085f69b3869d77371db448c30d93c0349f5c2e808a3055be6c348ac0a756b88c1619c26892b9c134463eeafc570d077538e1ed0a580849806a7203fcdfe0ca9ba48f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert558 : PLift (PrimeWitness 558) :=
  ⟨testTri_ok 558 3313 38 0x367466f3bc27e98e3ab9cb584a33270324d36a55a2f81ddbd2128e757b003209666c98a877ac534266d589279f9775b5b0c804a3439b93acc1b3e0ec61d50182dadf5d35f3215df64c850389039e0db5b1ab4059a24d4c19a70af646c5a6408f18b1c15d46fe97ccad07a5e90129500a13daa2de75faa3a7d553e2a6876e29fb3a47ae045736911e0b90f94d8c03ee30a5c1d820a20df8884acfdb3428a5c2638d5bda11f29449157123963987b1a19b37f5c3a34e0e9898aa9e3a86207b80bc98b39a17d21cffb7ecdd2636f5d0a52cd97f18d281808a6b3e9e85c24c7e00ca02436de244e615ab4547d1bda48618ac26f462d35cf551e346fa49c24a8e6d02a6e0f7cd914260487ade898b3721d1f13ad8a4a03011685e826951c36d2f17367dc9ded093bf9e689b050e618f67bc18f8aef4a6f2adf32a8670896e51cda60b57d5b20ce5017f4d164ae41f11d82205c8730c275be76d343bdb560b72a7fe40439660d712a566d3ba4bfacdec02ffea86cb61d913d669f22b7eddeb3846c769b88de0e8e17281141b117ce68e88cf01bbfd6abd5e344778ef4c921244f6aad66c30ebf883a4af9b8da434c3866bf125be8fcc771643db8b9603c60078451722827fc2f4abe82c65dba5923ed550ddb5d3d0c09cd950b1fa2113695335afedd488677c651149fd7eee7d444e34dacc6fb5fe3cad872747df1b17f0943fe3abc253d3837383eedc00c6f2f9dbafb8ec5db10ccdb1bedf0849c74dc41a7bde363150f65a0fdd95a3aca8831f4f516c61f2717244ba1caa0d33fcd5f64a69ff5f519761c400e3ae8316a810fdc6bab3ac3fc260072a34d10f8c4ecd6830e60b94fe7c23fe52a4ba08e6130b5e024045987cba360875eda543dcff6a83e8537ebc7c23bfbbd30cf0743cdcdee4102b52b32f03629039e4ae16fbb8150ab570ef7e5a647c9c137a6d7574d4aa471b181db7e51374e9ef96d8f438b28201176c0c0fecacf4bdc712845d60da3719c2fee626e7643ac3010f15d7b7d8e2e82b454105b13c153037e678458e2e99733d29f3cdde0ffadfe59596efe6d00bed9f39f7cec89f7f4d9574386a2c2102d8f73bf98a6d687dd06ffd950999f847d177a24f0358afaf8b7dee1d233cb1f9270bcb2347c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert559 : PLift (PrimeWitness 559) :=
  ⟨testTri_ok 559 8387 40 0x3250264ab91ea549f17cc8b8a987cca960a5627c43487991ddb1cb6d54327d49817b93c020547a2b3910da9266f874757e29287579537f512d36870cc33a1cb21405cf5fe75a9c77157e7bdea385cc3b1128ff2e07bb14251a367699c3ac65a70375016906fb4e3bf8e2a6cf35c772a2f4dc43317d37eac8fc1d2c8ceb2ede5c4f6142e28340e1f62b638b1bdef3dd0154fac22e49cc9403336171c5e5e234817e294bdb3a5d9bd3dcd34540d94f92fd9f1a5bb1a1272b09319fc93f5e81bf90e7377ed768ecac96cabb5c9965e70ecb6dbef202c515277665ccaf7ab2d2118ef6a58974c5609632366d2eef9a892ae8296d97be885461a082dd283cfa2279c5e25baf4518fbf32f69c88930ed622dc77623aa4d693b1a4510960269fad4e5df417d4fb71ed036d2bf01236dd7d2fe624e2bc07f47f5cbf29b6a86f62322bdfef09bd25e0357b5d38ab7dd47ce034fb73663131adfc655ac3ef25d7c547f45c74818896fc5e74390b2a53820d338c261916ef67dd88cb1f5cee3b18dd79c3e029f7039b70c888297cd288f02e56309627d7f50de47eec4d09bce961b6bd72181e9acc75b382fe4f8cf3511fe83eb151ed85a43cdc15547cb01c965085b8735ece470ec3d7581be34ce3dfba7b88775b6851b50a33738846eaa7d18ce98042b8fe47d9fbc2fb8b612fd2411df3aa3ec3cbc19b6573e74170268ca2f1f9df72af1fad14ce11e064139c6c4663ad36907955f7b17b615b6ea759c5f0d53683959dbd5f6d416d46d52e420f4ea15cd530223af6df49faf3601ed042c4c372de084e0750a9c2098cafb42af95392c965612155655f5e1f22c63a4644711c1b09f24373e39004db63f9d3ffc21fbee3461127222ec5db14277f6fefac3aa9d4d74b83ca3dc0063ec8fd8bb730487e7455fea0d94ea3bfeb3a5f4847dc32ab332eedce4647836b744e16846eb299c99b778de2c4f03afaa46600e065a4f3b664fd1cf12bc09fb59a14b744dfbf842a53c3b4c5ca7a30c5ce95814435fff2a030c1d2a87ea35892eccfe7c97b9347c4dbf934e2969551cc006594fa43f4298e775fcb59e5c10e977d90d70c9787ce4df5594f1d440c6abaf34c777399d11b09be0ad976f335d6adda2120d5423758454c1dcf3eed293e094267a8287a767635470fe57849b8c9e0f4f4f280320f102a035cc2fad11fe2036d6fcf27ad465ca270413eeb97eed01f9bbbd87c44e52f1219e91627054fa9a6ed503fab9e5b0c47799f57b8361548f25d8055d071dcdee24ddb7e8 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert560 : PLift (PrimeWitness 560) :=
  ⟨testTri_ok 560 331 31 0x55ca6f66b8ef8a08203072af103300a9b40e748e734939f4695c69f725195d4c4f4f62796b994664ea0839a042064e4dbecc8e0b70a8e8fbbd2497eceed03393e8163341a60c1022135ab42a28d9dc131041f197e62288b823c8583a9e419067cd36564168740f92d82ff9f6f8a068ab47c2646a208541b90ff23e9fbaee2739983de473c24911f728a3023486ca12d1d8a2f3c0ac7c959ddfda2642952e97e8134098bfcd501dd2c2aac05bfa34f4f308a6526d7a6641aa4b4dc178475f1cc47b95f8854f350557e467db778294659c1b65a0d19dd80d34816ff886ad095cbb33be09c874c3d5cd67b9b578285187cf65deb51b0421782a91c730ddd6d0e9edcb32ae391d3904edb6cb9eb170d5051cbe8588266461a79c5e418ef47adb128b9479e03c949b736e61449fcc8cbbcc8007242aaa0540cbf1293a89b192611312e006223c91e319d250843bc112f444e010651fbd52c148b7e86ac9d8a92a184db237f2a87a101d51493503e2fffbd486042f2f05b86aff122a082aa24ae9d669e94563bf92373969af0f80ce2c1d0e5df574c5ac35ec835d74f55dfcbeafc6cc5d65e0ba5aa428ccc02aa74efb0229d60ad8b57f1b688487c4911c851c1061d519cc52cd6dfa2307d6c1de7f238a11a2847e1d4cd639b72625575b607d1fc4de0adbcb6d07b3dcbfa6e3bd3c75b15b00ac47092208e6944154bc9005cff61c578b94cf6173c830110105648548aa2520454bf54a0605adeaed74b3112556984798667bbd3a9dc760b72419c1db3a62bf103ed30dd1ef5afd4b23ed73ed023852c20e4d2f084c5c76784a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert561 : PLift (PrimeWitness 561) :=
  ⟨testTri_ok 561 1709 36 0x66b389aa4709c51fd33813f601944c5a013412c1ad0aff4483ea356a65c60fa899a548f5909160287fdf2cf3b992218165d86866e1a611e8667d50bd210808223436fcd11a9d7040c209d0ae9d1883dc5897b1bede0b7d44a4fead00eea78436378f8367da70aebfa2899ee3a2ab12d56e592ee9099ddf974c5d013b7f0cd21c628abca2335daaeafa8f653917476e9e777a972ad357d286b12c688a7253eea9a9ef5eaa2be2315bd2220ea0c2dfcf4d15a594a4c9a27a11f8fa5641a646b3cc967d31dae9b4c03cc96ce6c89be4a0c1d8c6956a49aecbc8b15c0741f4eb621c02264e62c51e0127fee9ef114155e4ab92f25ec806b8b92a1596d1853ca25f215f1d252a5115bc20d2f9cb0005c45763309de99ec872a54f938d68dbddb8ab0b744debee9ef2cce1e5b7efad2682bf6710d14bfa13c3d2c8b4c314f9af692d83f1772b4471ecb4422e577848a4f9d82a51156a0bfebd36516b7459f344ca0db1f720365716dbd5b57392abd1d0af7721982496101075c5df36e741266b3513675c60ef1795a9b89ec7a1ef2afacb5cedf69c891fbf560a4ab9157dd3604b972bde143c399bdadc9f233778cf80ad67f18067bdb2d8e2483227f7aca5e9584fe4977d0d6096da8cf725fef68919b1b5f5429743fe62eb7a2d887557589066161fe4d42b02bb9b8eac570797a85bf1a4643af7cd9cf277b1a9d16732f25a7a2f7e51f2fc916894c8ee0e06bbef208bc80cb0964e5c6a53e0d895e9cd0edf941f6cf40a47806d2bab2b80b3c956cd194df5f7902cec240dae168df529fe6efaa9fc0e94506e3a251bd42deb0125aaf909d6eb8d352d9b9803205d3265ae27896efc2fe396141e10f8bf75eb89da004f7ce1457d393185aa127c5cde96f04971f6638d0a8ee09e2e547a898f0842e4440244107b746d91b35fda93cd1712b9afd2925e169f19755a6ab436f394f8d53879226a9f6771633c79f9eafed77d863efcf9e04aa261c9500bdb3feb67797416e95366f7c3b457324c25fecb3219b6acf7550b67b4294be77f53d762fe3c61f4612f5 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert562 : PLift (PrimeWitness 562) :=
  ⟨testTri_ok 562 2903 37 0x6cb4ce63d3c484636a4dfa069cfebe33d2beab49a3948b0e007399299652c4ec8817f88508f3174f12cb4317ef4f8e42e0e58a262aacb4ea3d3635564228aa7546a2d80ef50fa3551f2c6e0a46501e160d6da75e264f8ed3d085e07c6b13f7df7f4ce95d68f8b1ba303f9d0b8271e84a62bd0233fb6f48eec2dd896058b3194b35251d0b21fca19f7ae1221424fdcfb85250956716b663acf24a10f7db00af558c77cd00320c4d0a967410a1e07b9e9f8eff62fc2ac72d5a9988b6bce72c3e0c50fd780023e50cbc887a04c040337c1296fd6d767aafadcbe2dbdb2ef487ca0fb518a19d565c456acfab71ba5abd6f5f59176b7cbb822161f93817991e58132bfde583fbc72d349a16d69e2c02bd1445f68054ed52641a6a47d4acf237f912e323e32d06f7c09558d0ab4a60ed46876316d2e1e326622fe613f3f776375bbaaaf6d7e0d27066066ed3b3556332113a4abe471fae70b36c7efbb925183b54b621a6a0048a167784ec5d1b7529b58d5bd93a7a92fde7c01dd4b954b2f487adf35478c4dbf33cfef549c5ed593ca80e262317423dbb212af7de2b7141216ed06237c328899ae0ab925b0d1d28b6c2c837e177c7840cdb26d409a5f4bdb10a5c86d574f2b81eb4c43c06a6492ab20c9d7c90508ddce2e424429be844e55c4329c99951c31e32bd8a1bdd8548b571c7bfe3c54693ad7b61b0b4a9d014b5077fa7a88ba6a3685566e6a7c36706be8d5d4080cc1a0cc50773faffb7fe6aff220c8e2863270783f87b696c5c62d8fee7476b87ac08d6a35e9743e72c4352e55a609d7b4d2af79db85d3098dd980beb718fb0a3addf267edf6ee1d5894a08ee7e8774ade32391e0ba131799e39fb3bdac4cfcda66b54466681d2059c6f162a4a8d31c774c5652134d4fc61e8cbf557cb7962bc30f0eeeadf0cdc28f89616f1a30bf42f33ede80020b5d5be6aa118a87ae9a6d15a8ae4bc83b9c06bfc5c372af2b0603a5da5685212a142d819edf7e8993f106188a584fdbacbf067e7ffc4fef2e308f4ebbb4aa3982a6a9ecf4e778d67efc2dc02e7581826e18449393c2c8583e06e1b353a461cb72daa2ab7144517e90565108daa1a86678bebd9ca37697b11c90c600819d422aeea6cff59a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert564 : PLift (PrimeWitness 564) :=
  ⟨testTri_ok 564 2819 37 0xcf42ca2dd799380e9435b6ae54f900164fddfd2ec3e0b79c6cdd0ac100c99a7518865c75da7d25a873e2072d5fe09081cb2c030d04983e6f8ba40550999b522c22bcb9275d2482e98b2ec2ad0ddc49e06cb997bbdf0ba4d7b1fa86f0b34f81292c4fd254edd79cf9e51fce6e82e97bccd635282c9c2ffbfe69b7b93cfddf0822c6d7be0356d6489764179f62c8922542d181a3a972b720a2baad0b43aaefa2e838d9a2fff146d1de1827db4d8f00ba2639248a7fa1bb926f82bad4fdc44186dab0d69e92132fc32bbe0fd92a32972a072ab27136ab4bc37cae65e03a4a2bdf9cb05583fea0250fbd51129d7cef28830e96bbd57fc9770dc9ca7e1726ff977579a15413a6110f4d092487f461937ce3f39627bf7c004bf694202b92aa0fbdc70c02b9072fa030854e3c43756d191376cb400f79bc3fc747ce215c318f2716ddab99ab4a345522cbef64afbcff608453514560fbd6c4adcac319c948045febcce81237d8d5294fcbc0741f598400c42ebe1f7c15e1c1af21bcbbff8219ee36ba79ab9a6dff6b80477230561d3bbd1aea26e1aa383bdb78edbbf4fdd108d7285f2081a2dd71a35724aecdeb90e84a8a048a4ac6901918ad9b018689006edd90b26abaa0a7bd5480138b5fa806b1568ad77eff204b736b637319b6b3809da1beff4821d2c3e9b3380ae01bd85cac55b8351e7e4cc12b3bb797dde1da6f32e4677210363b5af9ba3e150b893f0860f0660fcff5813d2b1a432ce5a87fa27d612cf684abd3dc312282d1c9ac238d76ea42c18c4d963eb63b8d87a8eece88c9682f71a446a3ee3d96d16dcd570c510bd0e7289cf4a525d9e7dbbaf0b5b5b9a420d360a3be34eebd3b0f5bfc13cf78b22ca4c8b35df6fe06bd2a3aa35a2e7e48dd122fe56105b5bae50172a8f98ff3b43a1adf9748ff286dc09face8dd8aed181a6f54d59e482a650e062c158c078f86afcf98344ba013fc380dcc692a92935f9a3b58319b14dafca29bdb7d9d70788d04d54a074bdd0d7938996246013135e46b9732bcf85a105076418c71e089c4812878dff3fcbae81af56fdf8ab6e6b07d07b22acf56880fa7c9219a9d403cc92fb4c211d39f6288a50dd07cdbc2cfc9f73c7a05d49d5711def6b21cee (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert565 : PLift (PrimeWitness 565) :=
  ⟨testTri_ok 565 1987 36 0x1fe50f4ed7b72915541f94b3ae01468a1dedab7ac5498c37ae44aee6e26a298bd62ab6f4de84f5ec0f5963d7714a4ea043a5cd426efed84b17f7deef6bb3d5f4276f96205d2ac1217f5dc326019e3a0c9bc3c5abae9d43df98c2edb971a5bfdec1b22d209e615c0078d33929f105af149e355a511373b4f0c706fe91f26d70b5144f8d39b5fe0bee5425e8047a342e75de1be2d2113f59dd598df6bd0dff24ab47635c3622945a35a772d41814e58971dcd9c4c28a06a5aa8de1abd37babc1470e0396c1f45d09cf035ec17e0cbafa3a057581f2b6496e75d5edca6ab68fc38b192dd01923cfde20b87de17ca3e97d38b4f5a753281ae588684aa844758409886244415983ed45e2d294dad44545eb4703530c3f1527ccdb5823c1946835b3567c3b10d620b951a7d0f58e9ec277ca44c94d9d83f433b4756ebe731b16f60aae9cfbd1df1a3c9e8b5669563423ce10ff62874c080ab86eee787e3625920328d442ac40d16aeda39056118de4b7233a000c7123ccdf987bfd8aa33db607b6b1800d6c1dfe69eb3ba853dbf0672fc5a7dde0319be8ee46a22ecd1811c1a94b2d770e82200c19e066e98dc1dd3f3aa9ad3d5ad46f52f5b5d4f6026883e85a26fcd07893c4ff9f6bd8de22eaccb619613ef300cd1b50271933acb387a55ca7a3676a450c25bb0a3e3639df0dc24fa34b0b7bbabc4d6ac5146fe3c4f46dce8ab52b9f557d9add6bf5aaae2d3f62fdf48485d257d593b3b77a061909fe64423d12162716e5d9b66d5be8b9e1e378e9d952fe2b70cc0561f4ce6573dae15ed16e40400d833e808995b00fa2be9915261c339d5a7bcf8962906b4d4ac696c2ef469b685334278c43e228cb7ffe242586e664ae69a0c80de9d0118ef3ff143f89384c9fca0413565526f3dfed2fe839c322ae65edde6173ab957dd3ad9791a4ed1d6679c212aa9a3fafa4ca74d53f96d73b05da68ecea696797168cd98d695991d88bdaaca2c413d2eb283d98dbb943c2fcfc540e1f24e05be1318798479816145ab7695a9586cd6c5724238066eb62a7de1909c9224ac5fad561d0ef66d8ad0247475c31411c0222f676 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert566 : PLift (PrimeWitness 566) :=
  ⟨testTri_ok 566 6863 40 0x102bbd159357e79191ef04ce4adecd67f6e8f3494ec644ceb02b0bc52f586c48d4e9cb303ef501cb9715a8c434ef4b7cf37d55093a003c0db161d0a04dbfc268709c26e9fd6d1e14e1cecd38d165598c9dab510d4a3367813f2bf88fec92a71ff6fa95a8906f67b807713b9aeab272e23f6e7c6d122839858b9f13437a934928f1b0a860507c06145083561cedb695a937676515e3ea00ff2ab33eaeeb1d595f1ac21d792d4c82a3895c82a85a94eda9601862f6b340f22e0a76b707a59dab2d6f0a6dd42ca2ea44722a4e4559d73f0b6920328aaeb27540ebe61bb5656d5e86f00e871a389e685893928a96b629eb86de8780ce65a9aa406c02dc7628e75089347f72296c51ddd4e19f38faf48f8b38fdeab45c00460c4a4a4cbb32d6628e13e3d17bb38c02dfa3d7f224e26b2046a2c36862d6f88139ec79355006b796dd24fe4767b9864153c08c21a9409a9628eceb20d6b7258232775647b571bc16ebcf1ea8edb6e408c13ef1382d2955f806cab3b55148545d7008cded500c039409adc7116d992ea808a67fa8a3b9eba0658e92b3673fb4bb5103c864617f5b45c88b13a0a65779f1e607923a8008388c872eaca39a9ed423aa30d04db4a5d03bc5839570954dc0b0256e2d1c6f83051626c62e07ef54708c8bc50829f603dca426060e48d3c19a94cf0b422a28934581fcc812491c74fe6d169efcacb18c59a6cd8cfef1f587d3db01404367fdc4114f00e5c5f6e579da4b37db38be688c4477356584d7ace5f532c8fd9df336d453fb19c23d42d720be51587e479a01986ee1f4a38e1dd46edc479c35c878aec7bb0e89ca2b7cc612118dd4f8c0cb1562f2a8af95a0e8a9f9ccb1b14c79156558ecc95ba017128d2cdd2d6e7c54ca59898fa90172c3bd3a7d990c8c3b8bc56970af94d3be143edd8782761121ded2141856292c571f2eb6e29435237e49ebc7deff80c79e9565389105c045567584ea307d7aba9f8fbb2c4694071695fd3e3c64c57ce0435ed26b2eeaec943fbf076d16c8ba3251e6298f679b55a77ae0c157c49d6a21376c690e746d9db6c5c0542feaf38b5191f3dcb6667d2abadff695f458bc9498988229b9bdfce462b2ac0c30b28a08f0551a43c9a3e949c641486395efed189f33e5a48f2332d469b509649c0b0299364f125569fbc2d20555720121ae297049527d40061f1e7f812f3cc0f43a06d55781679d22fdcba5d8d79e2f24064408d54cd38a026836c6fa7daf0b037118d1f6b6539da79de618 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert567 : PLift (PrimeWitness 567) :=
  ⟨testTri_ok 567 271 30 0x1be4e588ea131fa2f46a62de0415d0ed4bd0e82c478607c6caa6061b0a6c53f9ccd95dc918c5478ef45708252154484966beb0ab6eae7fb3bef8915f9621a0ac08dcd9308842ff8d6f16e06827929b23ab4e55f27570b7476d61f11bbfda48a2afc2a8a66cbcbaec018200966bade24d283ef5943ad2d68e040adf3d16b08386d32da16e849c315355bcda70c6422c93c6577708e6798317a083ae5b42fc2a079b46f437f388766efe80717d70bd03a311148fcdcebf21748ecb7740f4a87d8e1088109727229ac092ea6f93c6c2910dc3ea5b4ff53252bb85deeb97627ae9b3e4c49d0a89509c63a5732558823d4dccedcc843c7aa707d421d2bb2389e89c93a196a8fa6e6a21c1b1ab3dd26613f55c2a4b306ffd6841c3ba4c306531ba969428a1806e20361930dd249a50f326cf4b2d24fd57cf680de94d5950c0583c085363d67b29fc5ee31999e3cc6ad2e7c33024ce26a9bc3fa958468fe520dffda6590b2e2dfe29bae4807baf7daeebfa827f79888901a3f30f6f9bef601c32708ed3e1ec38428c675315736f23683b974581c59b9638c36a0c4dbdd7bf636d20f03851281de569e3f8818d9236ca5ada9b14e9f0dd92cab03993dcecd3fcbab039859ab568460f9f21c494245086369ae9bcc4dd521f80e8a3293097821417b29ba4cbd99fd43028bf387172ebf6247c784972bccd08a70d8af79d04e4645ec065e05b548653afc01135bda0b36a8896e2bd342aef8fee54a0742f4a4d0904830f49d4dbe74c09cb8ae267ce068044586d6ccd7a98ce8bb071d15abefe4987 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert568 : PLift (PrimeWitness 568) :=
  ⟨testTri_ok 568 8581 40 0x3eed9746cb4a3eef1a7d7c3af8f12545a4d2863810033fe935f0f0870f8cacf4d68ba9637af4b07040d95dbca373055889bf6a7a75d5ba9a88d6dd9b6217004ecb1cbe5034bce0a56222aa7f27df87324cfe8b36679e17f6c53e168b0b4e29290ad5688bd273e65507c525cc901bb82eed8f27937f33d70f16e487c5a55c0bd2b20b62f5761e4c86ce6fadbb61faa37746eac9c4d4584f777c5827cd1470ce288195bff072cd065d46223bee2a6bf7cc97965ebd97510666b4af89b72573d444e4e1b0d041f4424a0af8b40e1265864c97792d06ebf6bb642c6db5c25c3b4254a7bb38284a80a35fa582e7f49c849228fcc8636f7c93fb5b9f954488813017665d8577bc5dc844e5353d9fa3a35cb775220a76761fc31b10fa9656a37af5a142d6688922390804575a66c0be0ce2a9637883e3d6d3778fa5e93ea64ae24a454cfc9b6dc8dae24443373d369549f270e64f76c6e8f9df186259f6a7ea991b35618acad773945b5ce008dd5978009bd9a53134f53da0dc72f2aaf80430abb8149eed44c90139b2315182d7d0019ac4a871170f1e7a03bf92064ad5dc53f4117b85b2f3e29441721b05fc726c459c4b2f96e72ca47f11d61161397b1de7b98ad5397bcf00d29b8905df1ba24ef7a9cad440ddbd65d72a8589b6403d83467992ed66531ffdab557ac235469e0c8b66ad7b7ede70be78ed456a678bab2858a557012b08b68fb6bfd64fe487ce123be00dcd9adafb9a8e9e9e1bf06fc540ebbcc4075add8f86e83940cce5839317647c8f4d70d3b247faa2db575eeb8508edb6f74a077c2f8b38bd2f6cd2131c0b607bc22ceb1ec7d97fbd494825e3f6239bb3299ffb63a67b15f808a6b04684407c1887c76f24f748196ab3a1faf4f512ea2ee73d048348bf973d686cf7378d1cca68faa998bea7a74b86f53dcacd97e5abc4f4b99a1b63dfc5188ca5340bfc351c40f86a7bafb899652860d0f2d260091faae8ce2954855623c6335435b9b58e87833e3b997365f59ff0d1ba0f54dafc12edc8f490df89bde5a5ba8112a6f91d50ce50a7c450183e2b08c4b8cbeb9e2b8fce00ae37e37c5dc3fede115703b5d1032e2e6c13fb38639c2505e1385720e161111387ae15a274613a87bfc38f8227aa220e5e99165acdab6dfbf17d1bc9bb6cebae2462dc528835477cc08815b4caa87db375bf6e42dc76968c5b6ba191489823793bd73a7c6766d0706259bfef6cbecd41a35fe5778a8cfb8b9ecbf78cd5da68e58af843bd675c77f617b94a706eedc3a367ad5b76f749812d3afc0c028f5dd692ba8f (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert570 : PLift (PrimeWitness 570) :=
  ⟨testTri_ok 570 6791 40 0x28ffb2d7bb7d1d0cef0b6155f7a2630a35fbca07e99da5b4cf69dda3f8c7f4128918264d4399b739dde960a5da8ab8d48bb96dd9bded0dff818b4ee02bb1702aaeca44f16393c12e350831ddb976098061bb30e4fb8a58ddfdceba211f9cf02f0144338c297a4bdb91fd7d93d80cb398ccc8a0b06755312fdf3bb7418c95c4ec6d375441c931e8346fdaeece5194477634a062823ac077c825858c30dc4ceb3281b7ac3a4f6c0107f9b824f9f73188caf21edcfd3ede6fa82b5e93db85affc47c912a4d7f41d84b3c1435d6af9f2f91903aec447b3bed7151704391804e2daea190cf4b049c7e2201b11478a21466539f37218162c1af994d407876c3c24021355e8665207af5bd7c15f3a5155672bda48a3d12de4e1f11927f00e4132882a3668b3efe92bac3d57a2ec3b05261f2249b835e39d3148ea7bef1cf463103defaa405b77d68c78c5037f7a47c2a3b1d8af4c71a1f719df40b3e2729122a1efd71b24bc4fcef2d9c9c796ebdc5271a129ad60e9fb5d3a942a3e1c861e7febcb22eb76b116e7213d9eb5d7d1ecfbf41743d9f741119e76564e6700e626bf5f78a29d75e2f29941b0eb776183ee593214a388d9b430b391876be8ce57a6b5e188f1c357381ffc18afb09ce7689aeb6a5e6218d4cd000acc353db33a9e39b2d6f878f90d9f0dbec4cc42ca08c1f82425383b71102ea07bc5cf3169902cf69e1ad9fea974e8bf948b99336b4961dbe3f314651f44e6e6384c421e2e4417d39be84767f9ef12502411db51c481207806077acdeb843b6177c70c932c173b660157deda4d0424e36aaf61fe48030ae877a09334b1cbf15c1a534bed5629669a969bfc28622b3f3395aa19979741bfa67410e892a3365ef7f70aca67142c786faf3480290808c95caa5fd5c6d46de4e3bd92d9948b26e11030d7611b86276a44cc6d15ee679efd0a21924aac6c725a974a5b34e2b90aab02ffacd6c64e5386ebc7f7c8c427510b66bce9a375943a9269b1c15c3c7583aa0e0721e0f67d26c3e148b2e1ed200d1502d2997437bcb1ec564e18cb27a1885864857313f8dc7f454b3f81f6e30c39ae2a92827e96154c7092421f76a332e153ee3a61a7642ba47b4ef749d192af8abf03babbd64e32e29ec2f6828ae9824dd5123cbcd3a8e9181f21fa7750ac6932153f2fef93490b63f3821ad6cbc132b46625756685821136bf2ea10e5ccde24136aaa9c68f957a653aec1d0272f99fb388eb96a19cd07126eb314bb3fa9e5718dcc0f0d14ec553bc9b5e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert572 : PLift (PrimeWitness 572) :=
  ⟨testTri_ok 572 2719 37 0x1b3f700d4dc2356542aaf1cc506ac7564f0f0055e4cd3f547d04fb764743a75411110c5426f653d253667ed2d2849293d38f97c597ab039f95b82d5dda9fe4ec14ca3928413c4d6eba5f5172cfa69f89ce2adc153ee2c422d9fe052edcfd50458030bcd3cdff87e19dc84c901f75fe8fee8cdf84116918daeb7139ca85232edf96d29549d2723d83f2bca0613f4931dc96493359c44eb606de8596644d8e1c74ccb10fe8b09ace3d22865dc8ba6d10c7674f439298962bd4a9a91c3dddca3ce1ac0798b5dae44fdfaca0987591afce5a0e3b6ceb19a138e47ab77cce44a58609e063a2d72fad91b3ffc292129d66e46770d69ab7fca453449cf330f12c31a8a8e6385a69e493f60a0cf2322aab51257e2a8ec0d24a10aab7ecd8d4e33e9fe45723c5376cc66e128cc598d34d3d15613fde34a1fdb37f4532f8c4bca243bbc1bef7230d5e8fb952c77725535b42ac71bc96c7ac2212daf128854a06b5ce29c532b9a9aeb062cd973d2b3032ec40cedaab886d9b0b632096fe9f28fd337bc93e31b4bac822a33d3d031d5318cf0a951a5c3c2072d9dd3ee14b0fe745db047fe47975cb9c6e508064040b100b76e152d2c2175abf1430eac11952528b96f6cf242af6b2674cb22ed432b2d943b9b2e168ced3d7f37057200bce1a6ab6227eb610f483da281cc47b3337fc8eeb23e1380c050aecf39ae88d4c008a1f47194affe26ab37c5daa13f4f7175e2ce6cb071a466c3187eab9f7818ed1e6ed4454b9649f82bf11841b76b73d521bbc439c8072921db8b560ef75047331aef09655dd985207e0073e3bc381d75eceb400cc661a9ffbdab0bff11432e88d524a151ad55f2ef393f3fb0a79e8e3c8bef282b3201cf775c34a5ae732adc4a968de576a0b834701aef99beab2253d2b1ba7119125b826b957d49c2c72d889786a7496d299ce9f2247a79b34b663296b1db12fec2f8c349464d10eba342018541881df9d586c9850ae0bce424dcba1620594bffed4f606e04d6b819970d6bb1d0251cac97bfadcbcb030ffe80857c24886e6dd70adc05b43cbbd12393719aa3eb5c3439b9703438f58bb998188aec4691fa2bc78e0872aff5332a9ef77feb57ee4547092c485c94d1b8b1dcbc35a70bfe8618ae304d84cc5 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert573 : PLift (PrimeWitness 573) :=
  ⟨testTri_ok 573 8527 40 0x1f568487ee962cedd556454421ba4e5b8e2221a94c9a6d480d610d2ad0ac69931fe772253e64822f68d889dffe38e5b640e8dfa2acd7087b1ee967284a014c6a7fc8651413a330b7c4b03d7aa6200698b2df271d25b6a54806864cb544c4f44b893869d82ea12536e0a7bfb4d2dcb3a7454ebad30cc26ae239d6b1e7fc7857e16c1dd81f996be05bf361c543c1776d5b677e2a791a427f40f0b39a5a26bdd58827bfdc90de12307624c3baa4bcee5e04252447097dc0ea31a26c8af7b5d96eb6e12568596fb5047d23a6931e9c950fcc12de2b866ff2fcf2801aa71bea669d5d6bc718403f64274de30657929c2af99f44e67ae85f29b836d17f516ecdf8459099253c07c0e72a04ed09a24f3dc07d072baed23d13dff39dff7be7323178c5f74f5e613bc2f683ade4a05d12a3b1cbfb836171329c7f4606251012c98ff3a8563406247c3effb70e6ccee98507272ed1296410e70c20cd9dc5011029cd23dfa71cf2cc4c1e976685169631f70a61a94b24e387d17eaca8007c9337b28447187d218e71285c08f2caf1ec6ef35ec0339df9e68344f3f3c049f06799adad30d5105d90d2dfebf76d6355b6b215e96fee18d488c3959b46f7177c0f1a4d7cede1a632243fc688e6f22465ce4f51365379f09459f6337a22c4f83a1944e23d13453f6795b7f39e9cc36a1a480d62da2a9363d9d1e4b24465525eddd9afdd2e5d10e07fc5e28cf6177aed9bf4db9065d997c6bcdd1a37e8c9738eede8293f82fd72abc6bc28399781fb8b46d633733424ce8151abae3c76ba1431a3af81f588d5be7bcdec844a7c80cec1c4fcf1032a44ee3446ae08edc861dcd85ee127ba685273158d9967745ec5aabc86b2cbfea2e957de986271e00274254938adeb047f5372553b7d9b5f876038845fc6e04af5d9451cac2c04b41c8e70134cc7aed2d4bbe2d1379e0ed1707ea6d55bf917542bfdaeccefe8444ec11020c23898b7d8041b46134222b6ab3a95ada3c2f259bca6dc055ea0c872d1171e02b5279d71b94eb6e91681ebca97839ec7adcca67ce3b333166c6bdc552052f7200623c37676369b172e39358fe27287557c993ccd83e151d88866eae9f44707de40d5db92392fb0fedd5c1700f58a5f79b04c1ab61b7e8858143d4923c81eb5eb84d5c3a1266f1752f6f0fa14b0b8c46d6962905352be8c7d38513562774fe6ef34c1bda7c65d9d91483df94377fd99741e30747ad426215a1275aa5795776651a61b4a15fbccc51e28d3053c9428ce1b8ad18070264ee69fdfc56aa233e0cb4183885cb776bf322c2601a3e34ddf73680 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert574 : PLift (PrimeWitness 574) :=
  ⟨testTri_ok 574 1847 36 0xecb99e011627af1c629433e3a9bb8593ed6d35e620d18774cdd637f642e26d19ed5ffc5ba1987e4bb67cdd9d1443a93e153f6d9731c0b24fe21c42d32a9b50984c042894f146ff8dcad5e0ff74f82653fc69d9c6683b6fa9490a1dd16aa02074321cc89c862e037e5863c5e2e4fb2b29a53393200ba8311a9df393bda73f4c162f2d35470be312c9fce687cf357ed71d043691e8dbe94cb10abd9e257943b15b92f3679288e109eef57600b271df1ba87c9c761f5d9ffba163da341e93586ee603b169ecbe698fbdf9636df77441befbb5f7c739d7d4735bf47f9846f7319e43344791923f1e7cc5cb84f9f05b49d5d2c19c43ce34d71cb9bee65257587e9a07529709dcb181756bf91180ef3cf0dbc3237c708411d155d09c10b79fdb926d671e33f9f8c878973ca415f12dc8409b7f8dcd4dfac6cc523ebec78aea3a613307a541b9c5240cf18f23bd436d4ca61d4d4cb453b716321d844ee1ce01ed9f02babc0e3f13fcb22c35ef0f7dc0d340db6f35fa858bb320da03612008bc2b0a291a9da57e714590cbbd56dff91e4d4a6bd2b69f00385eab3efe5d98117797f16af49dc4715d5f544d25b2c827ba95f7294da034bb97f99eb54ef9e9905251e210da1c6030c2ce6616ef1a2572fe822ab6ba6b0f51f013fd1bc4eb9dca234aaf326fce5e6db864a76a2b245de8541b1f5a39c1ffc55d436732c4116b5ddfa918c3c19e79c04e336dd7abc6416c48f4df44cca4947177730c123d2ed720a33b48ba4a8713a185f91e4b9155f2be70570ef7267c7dad0795403911411fecf12f7bdb8eb1eb2ef1d8475e14333647e7b63093bc95b05750e48a15473746636e71470140c6760cb9dc72b3e1ea0ce3418f3d12a0dad2f94dddadb43fd9808cc2206fe28040a57b9bbab6ab1f1660df35e6b986122c1d64b1bb4e915efd0156d7297704ac7e86e2901edb278e2a2b9459243c0679c655eb7122920f6953347f842ceb13c716228065bb049f400e29bb391a6644dffa4f0a0c1707346ff64b7347872cef280bec2e81544aaf8c48bda4e1bd3a21787aa7b141308dcd14f169d3be379ee64eddbacb7ede3c11d20b6c0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert575 : PLift (PrimeWitness 575) :=
  ⟨testTri_ok 575 9281 41 0x50b65446eefa755d6601832a24e5f4d733a60225a48333e9333c2673e1a47204f786327f0fc6aed54e265d4a62c7e377df1d764a2306e394a08d539e0cbb0d6d240ae38a56c4e347c0e654d4fc65280440a6c6c741787a82ca105cb4d9e9e72875ad41f184b1c71221e516c4a3056162627cce0d97a6e328289e4d10123ec7e1e42ba64874a82aa3984aa39cb3b5c93e8087449b593c109901700d60027895504c433f71c05a6494d38117434bae395cca6274d50ff93fa8e9b1fa345c1e91a703711d9ed18e61ff0954ebfea14c32f993257d9c047a7b02a3a36e738cd97c696544e102bc47611a33122f1848e9c2ceb4c093b9d6d56212d8d0ff37f3133a3d74c90635a4c2fd979eb6fdb134ab25c140a0f21240a20de8efb21ff7df951a068fdf505ca21ec9fc8269232ff658d2df57f435765bb1d448ee742a84073fe219fbddd893678b0e1d59a2e29dc8a687d4852eeb6a353ff2127aab41713e6ffd42452a898e8b2419c890c47c3783e3b21510ec79cfb6924994a08967e0cdc791a6441701b75d4a08b456529c87ee3a11cdfb6ffa474b59745e4566dbae8c8e9566f9a9eb5fce0cd36cc0c35ad59952f1b2c496199e6d0f4110e902d3932b6c12a98efa042dae1767c90b22d7d6a17add9fab31af9313d3797a70198caf54a41a7b3193ae6672decba572a438d55c991ff367e9c9aed3cf3573cbd102f2f30014fdca6bcc802f02ed5779e13d3c6715d2c7597e83c1043a5c5f295eaabf8ed9cc876276edb2e58d097ca87a47750d5cb279cf67ea394534791444fc899921f6e5f21696225a9587fcfc53a857d7d89405f227694bc71801cff093aaeb2751de28c83bb560e7cd6c2f51e75ad13428eb4fa26bb1a3b5141dedb8d988b9461732e3df7f0af3628ad89bef37d3fbf050438bfb4b7448429022064442b179945b0253e7c6786bbed2c600960bf1c47bff5467827e2c102a10a438a672585c372c351b4dddb07d7f84289b7bae2b1c787323ef60e01b0bb480a22a26536c87a5b0423a152056e1e03c1f22423eafe73db0326b1d0466cc52e143ab4e6a074178916a80ef31157c7c9f6ef77f44ace68040cc00dabb81bf068960d527d5cc12d76ea1ddc6e741188a85834196915397969a07277ebaf6d91ff7825576f6ed699a06b9202b4f749a97e0fc7a2e9659f22cdde3bedc840d3617b7c31a3b5fb29de771c9ab0f6aebcd3e0488dbe636151ec2e2f1c6b64c8b9dedd353d8d6466d014419f90c91f5c30d4930f084175c7caa748a0fee26fbc511704101c0aeb0c0be64ddd89df961939988ac6eadc86232d80f98e237355784667 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert576 : PLift (PrimeWitness 576) :=
  ⟨testTri_ok 576 11239 41 0x13faa2edecb98881606f789a96ee823929b652820fcea45a77e7baab2a5b236a5032210b56dab3f1356daeaf43431ef8ffb61d5453b841058a81a875be6615a94f3c2688ccee2e0b8f473a2dda1dd87ca11118cd670922be37556c4b860e2685c504c7a0d4e9ee5abc868496e40662c52582e60dd5eaa71ac041ca7f8b28872b911eef3312f2cc4f8ef55c0164760e583cb43a14472032714511c029edd872feecea5b2ff9e5282c4cb73721d206d14e2c23a93d398837166e750e44dcf522d1d0b273fec8953b3b4d5fb82c1fd877f7ffd3c63e490bc9709fa23e9d5683a8f583b61a9491e9e4bd0cf1788783f93327e79f0c69fe6d7119703b8c9a1f02be5e18cc4ac95ff1bfc1262a99f46004ee05e1d9f035000760f3da24e7a7ced08f3089b5662648604f2f1354f3796ab67451b033a3aade4fa49b74fb9a69703d0467c1b6ce4853cd259322c257af63449f7ba360cfdd4e1a8e1bab610c463c3ebcd403fcb4ba85fa7be75175831b5e171c308955a4b6e845703912191ac65e38ac5ebe64ceb1e4d7633d6b15f08e2c59f5f180357ae5e074e1cad27b41010f375f765d9d40799e4e034c2444fbf53362ae1c854133a64d21470416cbb55393cc8a3d88d1138af2a8ffb3557d234b048187f44a2b759702a2a60e7085ac3904f0e6965e4f9db938be0d03f024cd3d67d9b4380933223545083af8024a0ab6109d57853005f8fcbed24f28ee052c45ea90f6a3613e601be6f60f10db5db5941e5ebd9000b6456d5743d37482a0bb568cae9678b3cde9569932e080d1041b5966ce5e683d11f60236b99513bd264523a6c4a09d4c1ddede4ba3e1beba59372b73b61a2c283cd91856e4391d5b699e45c92f3e54ddb30d224bb518871b60cd29287cd13999cdc0077cdb6f5d6d80e87bab282fcd914aba1ddcb3aecdeaad832de56af49e947f53b2aa3a1454647eda7a1924226931b1cee9d71f343058c46e3312de902264dc3b0414e3f1200a3233ba5167524d5ab9b197ae5c01c8a5d896a407edf1ec7c3b35de0b7261f894d5f6caa23a261a53e75372d66398d77c877c280532982995d3d2c5ded4f32f299921403c057ec1dd96ebece2118d08fd23a061d111c810966b3a60430f8baf5f474b6423306ddadb459c3ae39e561ae75373630528f52997f377a4c106acbc49f69da9015e1089c4de89c277f7e2cd5870cf0ce62390abc4ef9b680f96d60572a732b9af9985812e3d181c5eb49967868c9466303471a8734ebdc7334858c7271f68f44a1982e69b77552457a28252a63b68261a0beecf9a2e214c4232297f4a5986937f5f1e18b6bbb6ace875410c8d54296e5cb8bd95499ab75e2b7e439bc2 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert578 : PLift (PrimeWitness 578) :=
  ⟨testTri_ok 578 773 33 0x261f540a1645ecef05077e0ea72c592b64bcc2597d87f92f041a7e5c5f2369ad9def22e4f29800992b5bc3a22fefe5dc3ec262c50d4bb0e57deab0dfa978c16519fd5f22d92a30d0e5d90987aa0982685cc9453c311b7b4cb3f35d0b0c5f2bbeefc15e0dcc3f3bfaf6047048bf34979373aea968279962c5e5ef96fd95fa6c35a8f487ed58c9a9296d0b10ab059e6094c47d9db5b4ea6d8fe36adb42e506cce823bbc7f25155a5b57d1b56b824fddf7db63fe43339c1e00d20846f338856a937f8164de87a9ae9080e8894680d0493b49bc473d6c845ba7c29a38b4c45b699746ed320fafe74ea6a48f9819295d30ccfff0a77034850c324742069672f91b90e5b1ae2a84ac866421e08fe08f15e17f798e6ffb9372333ce49f0af84d70999ec8a942345259e5ec9ad6d363d9bc3354482cb371ee1f88ea71e5e3aabfa00bb817fa312807a058fbb97aa6e40e7e352a6a549275625d8394ed847d53738b01cd0fc0e6e40c20b9110709f9dc977e56597e6ecac3463aa136e955009488b3e1f70224189078219f3f2e6589e944335e4b7680e424b649bb16d9e7f74837ba74fc2d9f5d53a1e87d33f51b982dc45dd03224aaa29101c2f345eea948cbe184af9d716b3408262e8082a3f4b9a1004026eea418857f629bdc57e55a13b495be2073501488d9727e8ce0cd864d52811d81663bf31ffa62d2974548ddf9c8e59e3b05c5ac04d446563f8a2b10ce0b4d25bce6979ed222010925d1732dfd44b343a9f8afff4def68af1a47cad8b686bf7431b079e46ed6084dcf23a629acba4f0001874719b2f2dd06deee18bfe58107381fcbff255ccbb95b5d780e975eb8efb5d668c2fe7bcf02c791dedd871aca27897ae4a25b200701f90633ea4e17ef7e76f097d0c546f5ebb400a045431e9583313dbfbd39dc20b6ee0e59a72316159824728a708eca284b7eda8ebe6c14d0d7051d2fb51ff3a21f1a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert579 : PLift (PrimeWitness 579) :=
  ⟨testTri_ok 579 1999 36 0x11544b45d8ab976ab26fa37a22685bda09d3b3603c259f1f9d7121389d71fdd9a192b4981ff6e75297c72e744d7d6943ecc058c5b0e01d3b35dd901ffcdd63cb2b79279c6a940c20d50ab27669c663209f23a0454ec3014a3f471082988c61efebbed5a2a80524ff5792c37055f434b42fa79ba82df195834613e40e4743b21e130563e3027d91abe2d22c7133d634701d9645be0d7f95e48a327c88d4fcf60e6bae81ce830fabba4713e307af43487cf12eab97e7edefe4ac7fa234c56f3ada82ffaa65d08678582d25729b9e65f30d50774a649237d009a0fe6839ebb50d9aa35e70e197cf6c0773b2113faa25c53a7e8b7c1a2e90a3868f0cddc82bd14d4cb5f67ea4b0a8b8ead6119823197aea0e9003f4e3f696979a8b80b9365e7fb7ff4554e603882e72fa21445a99ff9a2218c1e177cd6dbdd23d5b23fd42d61a0f9f1b70947b0b2ae735b3828734d2b9d67da97d69a197251839610d0b9513e1ed7c809f18829165978bef3568655b2996880d5600b576681399164b297396db90532060e53e0d4c7929c12cf11953bc3ef7ed0ae394c2b4e1bc166bec0cc6f251b3d50c5eef43a2f6858d8e59c525f08f221c73fc242fb87c15a9588e7a00234455ab1e4615c84507da1f655ad1e75473ee837b56ef62325ab812b88227bddf9edf2d0b9a7d93372056882a80416f88bd0513d82e4813ba3548f5ac183632299e8944a336eb103725e0e13ebeffd0ab5cd27f929f07653c847a62c002d24c1bcc30b9c2c3393fb61f1d99273a1d900763b2ce36af52826c208b6722ac64231611510ab736de8fe66479fd4d974706d39e811ea534f3619ffe854da4123c836bdb44d5ce713e04926b31e8347def10d90c164d32ec9df68d1c98318cb7f571e52b297a1e2b4fed798caba5dfa4b454ad0c257f4f0b172ce13d93e7b6d9575229272bf352cff4d5d76a44ec65443b7c91bdc4d9e0b6725bf1e0587b5b11cb17346980b6715977f2fa497b9143d8f9ec4be89653d6b47f4261778f62e419b7a83c58960faa8e8544f6b998c9d0a5d0b7b5d6a1fd87d4d57fc75f6786fae760c733585144870db4ebce485585dd0e1b7f52472caadce123722e1e9a8249 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert580 : PLift (PrimeWitness 580) :=
  ⟨testTri_ok 580 9311 41 0x239a05c0e3134e85be7c8efe0944e9c68d5d817723a4e49ef7c54e93dacafececd30f722b065e142c72ce0ed87f73ff4a6f5f008c5985f2e16b02fbe6b45a93d8134f5965225bae162b0ef00f12f688f7f13ab3f67990beebe66316deaddc6a48683c2d7078bbade2dd17ed1ce600211644f25950f33dffc311fb6554d2402a0a042ed2a34a34185cf4c45bea7ebaf9d6cb2e17cf3d800ba74b817978864d594b6ee98c736addf203369000c50932f0ff5ea928ed6f02b0e47b65bedc495041c5901177f39eb29aabd223bb7330baa0d7eaa991ec954067dd0586ea11c47a6a78398e5a41ebc1145c85597967d37449a49b6af0974842dfee8bea1e1e2850baa5bcefe7f8f60968e29c7460987b9b06dd462db8e43813148e86b70c071439ce9a7f06f30ca7c03ce49c2d8f7192f6c6badc87a8875669ef46e32f5f9e91b94b5d3b3295ad7ee8d7ff0679cd82fc745cf2b598df4296f786904d5beccada03c451ebe34415c3ef38b997ecacd23a46ad44fb0c91a7d29665bbf873a9dc7d734dc3d7f137edfc864beb831011d6668f0e11f7b92f857a35094dd97c069e2863ea11eca41c541ef3dec1896c0ba431772a8ffc412dd3de7bda8f86a1d3a1db81c263ab485a871e037f759a19a9b7c06fca025960acceb7034f2b62fbce1571082b3c4f8f5635b7d4c55626f71ee102027f54ffcaf8165389003e2312a74a2e049b25b1ba8cdd83d21bc7d00d8ab1e35f0d8368298ce4605bb16330958f4a5a141b42477047bba5cdd6737c0040db569679327acae0690bd6240970b24074f1d3999b941c6ac2bb1c65567efdf02cf575f267e62749e32ef62f0652505a5a10e85ce02953f45107434a81099ec19ac80f67aa1a268a8807d57e44562cec535ad14688ebe63c5b38d4d8b5fcb129c4cbcba79a2440929f8b7a2b69c39e85d8f41ada4244ce0385f5b7a05b411c3cab56735c5f96653a2de7b1d25714651e5f1d7060e44ee72ea7d3518ba1d5368284e8e5f8f53aa9d76f1c32fef66f842dcd4f59a070a230d8306c6e2ad1245fddca562e25007170317c33a4b78d4c9b22a9117ce616698a990036b9fbf20dc6fd582893a45df0c661fe71f05e3bce9a116cba1d5dbf8cd9ae88debcd6a782b70d5e1937bcb316259df25107f8924ba38c73a6e6c48e68013875d32dd6bd6c66a8298191c04f02fd033cbe2c5136f64db741528c5985255adb2d411120da2b1b76ddcc55fff3cd5fd77f6f0a6909e58752a0ffa3fd32b2154f75bbbf13ee203a129aa835e267eedd8e6ecdf4159967d14aefc2178198d8e02284a57c900b58e37d7c5cab4e7bdc004f369ac2c8b113b55ae (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert581 : PLift (PrimeWitness 581) :=
  ⟨testTri_ok 581 4153 38 0x751b5787c01f998107e51c0139d6560f707b71b1990e90d8f6b32922019f6dfa25b94fae81135b4a8ac7dacfb986c0181014dc86e1acf73eccf8eb09d8d330df3796056b771647a2134b3df061c3e3d180019cd15100c0878b027304331e772eac38e5b607d54a64c011ae0ee7c40d42a79e0bd34a9ebdcfbf0e6d6eb47ce561d7fa9a07bbeb3fa17ecccf071a714f8765a6ad54a724617fd6524416f9f717394295bd834809669911ed157e5a370fab74cd1be6aeac051224aac8d184113e96ed751d3e752908cbf2f9aad673177944d335695b4530d6e41cc179f6c0fe7c064ad77384ad10d1ab57c5a34c0f94330ae46c51b5ea0179fe01cf6935d5f09882dd4196dab2b786ac7fe20f99871fe3e4e68abae38d82c13e6f85c5e4dbbe6ae3ee2d46f2d7fffb16f3e094ddc2b1580e60fd6255de568ecce53540ab3ad1a6ca53a5fc657b43180e86a418bba450a74c00fddeccd4b203e319a66e6a3d67895c4f39bf2078ca88fd67bd637dd378f377adb1adf9a5c8a0038eef2a719193447a18d7b8c51f5c0d072446c51e013bc27bae93f0c5dc91371fcc6cf44cae5f40788ff63001c0d2c6d97cf289129e4656535417a7e499edb75e2d54e8fb4305f1ad963632fbf1feab76a47be74d1eff6d9dcb17d69d4acee7a6244bf053c5fb5b3be5f934cf6e633648f5dd3330abd9963f03de0e822329683a25adbd68b2c432ac6fee586ccd24ad30e84d0e9c6ca34850f7dcfdb3cfddf755697602567f92eb3e5ef22cacad2f75681c6eb30143943d6b3798709017acc6c0b3e811f2e65054ddb81d3377bdb06b66dfd6887fa5d0c6fda0474b43d44991d05332666b58e6c948368b700cb97a6d6f6c5fc363b960da1bf09761d01c0191d8f3382244c763a735d2e34ec26e3a8aa75fa6d5edcd2883bbf1be57d544c05d8d0b80740caa01cac1c7138c22f08b79c5b5435ed7ff7d765260433ca32821442ffa74a2e2e41ade8fac5be07e277aa6c58274e15bbdeb4767a78bfda9010cf32106d2b8348b81119e0f39dc8f556a6457047a459f816b4325932f038c37acbfd036b4c426e926a623271a75a772179dc008719076cc3d23c1afce9b996ebb07f79569a14f1e221de46473cd85baa75dd989da6908001ea2ad3abf614751496f8aa756323f5b71ff5f92bd98c1d2808d145b9abef968897f4c7417902e695f355457fea6fe086efe3866c1e1030ed62d7af6 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert582 : PLift (PrimeWitness 582) :=
  ⟨testTri_ok 582 311 31 0x882b2fdfeee9be4697231f937303aeeec2cfda2370c8e8b4a01163479f746c717d61cb79c4fdcd4dae73e1a238e0bceac5f06ea2741ee86d82d2f774ecd28fe4087f682234ceb9bfff9c60292edc39b9b6acba1a442c3e29593de2c2408d33cfbb63582b11c4b0871fdd79e2821323207124353ba831c37d3a06019be9491ca669268fb841119bd1c809b62bda6172ecf907beae33fa49d7d415b0dae3ba0cb27320e6bd98fbda6145af05bdc59928b6051d32ba7f4d0773e6d3c40f55f4cbd11a5a2f321b5cc994ad89b0639212e32f04b308ebbc9a52485c154775858955f2bd33632f882db66f7981202945337855b0ede318522c8ef65315daa16bb224d001cc112399ca8295bb705a6393e2d709ba1eb21a2d275abcd4d92aa0d6d3a2a670b6a0060955fac33473c7d54fd7eff635f9f63341cc55f6478cd58ab9f0eee580ea8d3e30a8a3e9c0ee62031ffa26b7da9aeca86a66a983290538e71ee2d6e04747866ba416d4b4635b6b040254def381775a392e27ed1fb3925818b21c28a750c82df9724e5c14bb202a7a2f2631580722f9a4e2dfe9102d69bd68a7dd7d7b446d6447f5b6a0ac4b29b2bd73acbf26ca23c5224c90df6211c1eaa07bec306dac14723113ca9f4f299dfeb1b0e143e61586fc1249ae2e57fd4dc660ae40208b750813e9a49d043958bf6697943d969a5bee5bdf46ab427b00fb743f926cb77c5d1af2605dad547f7a0b3573b4f05179fb2dc326949983a4d1399aaedbbbe60d8a98ca3f72a7d6402e817ba98acacf2bafa623b85d4d55fd6596d1945dc990c1a18c8f81230d8e458957d5f23175383751c3e5920c4f80babbbaf (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert583 : PLift (PrimeWitness 583) :=
  ⟨testTri_ok 583 503 32 0x754889cfdb12bf6be7a4b3ef6763a7ff86d2066ac0417665c8adbd5855d6a5901987802c677ae1fa8588e9182206cd4b3b956882080bf268b02a19ddc6b891365a9adadbe874f90849b4cfacafb4f2f45f67e8bb7585b3d6076505667a3fdb7c9c0448fb810aec9c474fb35fe437fab595ed3330f1e538cad4b8023717317944b3d1e36fcf912502bc6ee30b3e15706227e1ebb4b616b3b9c6682055a93b9ed0e744209fcbeaa554f5e62e44d85f34f316123bc16292917eea01655d458419f9a0e605fa196ba8635534c064280bfc5e50f092a009c5fd541cccee7a5e854e22f3d4fd848a519b83a90f0a544c2dd974f4f29f0f176ec5e4aba269472a30ac1907626681862aa1e3321b9d06cb8e6b449a05bedba8adf6497f949c3a37dec43e3c9e958850603647855da5091010a33897892251ea34fae755951e35715446c03dbe56b8eab4aaed4133f5383d794015d713d253411b8925c2f91b2037458b22243ca21f06f4c7451f80d2959f1371ac93813a7bc469af43823190f13a8d1540a622882fc026939f13036d6ed0718cd54f1855d24024de3bbd8415eda0df97ab169a4ac1e1765fb20a8ac925c3d7db267c386a6edb3aacbe2ec60b14820b8424426f7148a458c8d35c104f1f4a99fbc2e528cb04543f476b704c344c6a68686d1da898b0fe855e508ec1c24b49e817998cbfc76f157ad22c9f5db1a4294f4f1450c53e84129244a3a36c10257246e120481a563037348f1b2725322e9a0e8ae911e47fd73c5db60c3a13473db87e1315cf88bbb8dd468c5d6a5211252a36034555408ea63579d8302979b06d0071129a166b5e0144ee2098e8be7eb322c201f00ed52af093b7c2ec3e34da89664ca343a85b22c4d5d0e5d4261592af5debf5f639a2191a4022e1ffb6c50ddfb1de (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert584 : PLift (PrimeWitness 584) :=
  ⟨testTri_ok 584 4519 39 0x5229bc93140f74a3ba7c106bcc54b4d354b39dea4361c9d498ebae24d5d8e2a6ce16b1f4afae9580ae9864f477130fa3c1cff303845da8e065d36a24ee024615304c6842382079bfaa5a489a043c9d131065448c0430104ce808ee9996c4bea9922bf036b94994b1d4176377226bd9412458e0360ee2850292d5f6387a8dd0d2de69239e48d041ec23fdeaefae3b8122788c224fdae87cb4ec37198e2ecff24fd805a5e67a235b00ce5a8e3bc71ec371adabd973267b5fd450dc35749bc2c750c452b868f2848b395f2299ac66f6968519c83715204564e94d8549dcb146e27f4f4fc91bda87e779affcb0d36a3a2782e3678d9e8fe43fb57894ff027d6f006978e2279812372c5f75e0a7ee183a168e068a9fcdce6904e774f3a3a84ef341cb890b86a3715682c548c00adab0a89107ca24b694b01c279260b4067422cc0d1dd13146c58cb42096e3192892a513669ebfa23b34eff3a4e910826725214a387ce61216cb7b584a75259fb5b5b83d3569c351f5549679ac57c0f998506be3615d401822369f8657888a9d733f12d8c5f7a4c28de246d9b100d058a6ac78255176de9f7a9011a022c9694d3b4cf94909924534b1bfa404b8d667189b4e7dc95ef14ddd2332ad4d318ec9a71fa2095617aaad3fe393da67c32d1245f5a1532396989e5c18a7b9c892c9a4bf6eb11645ec22cd9ce2df127b39475beda8fa08e74fe20e06502cc3e5c9aa694d6ff0318d3724d41e48a822744f2b778efc3e7a2b564eb9a303c2bb1f4391a992196b8b54268fbbcd2cd2f928dc07472895267490ac86fb3d7278d3b24a64ac4d007629a36491da6c7c63268ee9504ad5d618954e583760159f383f59618257866207b04476fd0ab96e3b65a53bc177e1c6323df42d1bccc6bbfead4aa9944a2aa34b678a716ee239f8ce4e15e22bcfa6403fe76eab8129f88cffc50698923a7bf9e7eedbd14d6b17858eced017fffd33c81070f5472da37b8bec5cacfc81e8ec76c16b5e9b55a0952d3bdb07a5c4f0b7e2502462dd3977ac688fc84a794f9b7ab5d31d948443fb65dbad4e190f0812e64488c5ad71458d19408d00c18f91b21dbcdb19666bde3b2e8a3456a4973c5f938554ebf361ca90842b4bd22466e79701890a91c9eba7b48240e5f08fdd0538c3f07f9c91802dd2228d54002c0c8ad11e5758af9aa6691c101dffe70cdf650e9ba7ecf04421e94cf0418d3cc0dc3b97e15cefa3ca3fc989a3d7215a0b0 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert585 : PLift (PrimeWitness 585) :=
  ⟨testTri_ok 585 7393 40 0x22a08e5bb002b5b18e0f0612a98374272c64953738acac89c9b758afdda59234913b311bbd7c5945d3c477a50eec709ae857de67819e0a7c5eb6e7959493ce09cd14acd67688fe5591dba0e495efe0c296a3ea4d8f3b2ef9984511bdc58d7c9b36529e721a7c63cd1d48492437f7a6426b3f64842b37725cb890cfd8f2e23259993772e08cb46dda33d0089fd57c95c245cea57fbe6b35e57543c22c36f87392f7018080e135cb518786370263e3aafe63398366948df8c8e2850ce994334fb01b32077b5fab94605f7e775cff0f48de26fae36e757ca4af61e0b18d310bfdcaf78c286aa0d79f5415a6c8a957e0af365461eb09c845faf94c86ff06f4a669db430651f4427f961be02438dfbd04112b539400c648ef26b9e5accc5645feeb99ffaeb54f13ab890fe681a78cf84389ead2f0b6e256c171a9a5d6e5d668e3343b65d9213f185948afd2ccfbf1ab078b626e5aadb19f3df75c7402d58c74b594e30d4179b7bdc26de35cc82fcb37bc397cc3c4ffea2b9880cb3abd8e08e04f9554210bffb568f235425de2b5edbe6760f4ba3974d4a9751f0ab7f9a3e575284c5bdba8fdba9fbe207dea4e4da0418956ed8699c59384564293963b59e58a456070139602eb9951538166dbf0d1a8d402406b294d09a0cf4d8e36c688ab4c41895ae3f751d5c73cc57bd39a8b7ade8cc45a18f6476d055cb92fcf00b231b006bfccde2a8acd98cea45df7b2c27b4dc9572feaad681aa4ef520d608c48db2251920da0c376bc857af4016cbfe8e80e1867aec4fdd9110b56176658bbb2d89224ba5cbdd260cb9e3d999a6013a0c1bfb8ceb2657518534e184ce45604bcf686ae8234b53bde5b490b0d7de8b62d6f5cdcf3301cfde81e430282051dc04301174d4590d6de7709f41cf89c5c17b7a017dd149fb2712c7f75e6622992f42acb253790e3f62b93017f4d4ff00fa3d93f04098205aaf9d7295e707ee6ad4339ba5fb2cbbbf0421bf7963e3f7e8a1c705effd36ed37cf7e79908b132abb44f83fa78bc970144881d1ddb9915c72c5a92abcd5a672dbe6fe2b8f5900c1338f10c647c455e42725b28830c692f8b4ab3de9a50fb9c3d98009b068b564077abe1d1178cf2126519090ed05262c66374eb8b274763de07f55a2c1efaaba75b4f27cbdcdd015401eb3875f1078b455c973a24e72a4089e6b1b0ad8dee51dc71b09be0634e975e9596118225d2c6f29beb4d873be21a88828dbef5e795088e5a563d88bbe9da3570af41d8f351a12cf240ffb8a26960366fe3eabfe0b0f19e78e3872a43d1f78d1e54d8fa05bda3353f75ef8c4d (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert586 : PLift (PrimeWitness 586) :=
  ⟨testTri_ok 586 17 22 0x2250d52580dd2fbabfd28bce48a24d52df1eb756a7da9b3d73dad4c0a14db1df31c8a91c4eb23f86d0f520f821d23b65228b0580f5e5123ed4c592592beb1a9904459ba94a1ff0c3938009d7a14eb53cb494f2aecc3e53790335e77f96ea8c0a9a78c2598a91d27b2012e8f74db5f3d7f6b8fbe2dd45edecb2a40a5cc933f361910f4a5a98633ddc32fd61f84549777ea736d1dcc9f75972d4b31592575a3fed9b2828d7ee42bf32a7199dd6845384bc8ee40b44fa0b220950f90a33b7a6c095cbc583a8e05b8158e9e40e181bf84416f5adcb618cb3f8901806e6c51392aa53bfde05983301c8b68ff8a78cbf39273968f7e1d865546e21c6cb57b4d7f7c75cc6c7969e9a9b5e8c3979bc8559f4024b860003724ceb394218148a0394902b4f89d12e633828edf1f71ba7e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert588 : PLift (PrimeWitness 588) :=
  ⟨testTri_ok 588 389 31 0x78b40d02ccb085c38e088d429f94770d362b56efffe945dc210f700e146d6b3013d6fcd505e266f617277a8a7d12816b0940e6336b08ac4eb175c4d11b42301011d241a3d71bfac66380193654e07657ebcf04c8dccac245c4a4ff830cae28cd8b0cbfe184bcf77d5fe9e346d103afd104b83fff6b22e9d7dc6cced6e5fc6cb0ee31504586a224af6dd0a5e8577f9cd795b9ec36d0ee184b57b0d869d1bcd3e53b4a6c66249569192564563e6d1053785f637aac6cb61a6b23c95a52bd74f2e11975295bdfcca93f5031acacf730d90b6e4100e0a062ebcc37b03045292f411bbb6f98a0f49a1a1e4ce85af812e580ce6bb488296efaca4cd3931e205598067fcf549eebf4d24a5a6185c6f8c177c6070e818498088c49f69ea8fce8d4cfb2044d5d540a047b2f05c3cb78a5cb96fcf82f0ac36b3d6d6cb7d8451562fdcd638280550dc6835be0b3593f74efe8c40831ef7f8f5c42ad2272433e1786c1bc89a5da9e1359a5e849521f55ea0fd50d6546eca71d42c6b2a0c9688a8f2678dd9140b8d014eb994805f3cf352df3e6151e4e8d8d066419a57fed234c5f9bcc6a1ae2cf5794a97168bf274fbb461e11efff39931a6dd4985232304870851ca4d421436a0fa59ddf6eb3e6ae4b3bcc865fb0d002997eeb39c6ed481e6574ace3210140803d45d88190aac06a708c6281dd44e0f2af254093564d1b188c507b100c139ce5cdb3a226e7eedde522115412c2fc8b1a451eecc022d5410d68b200819eabc63be78546ffa121ab18f8a6328d3919f766a67725457acd7ab880089a8c75849aceadffcb8f8dd6be8933f419bcfa0ee0d1843e69292c50a9df61ad441299de1efb824c202b29ee01700a825cbc855ef3f4a0ae1e6fffecc86 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert589 : PLift (PrimeWitness 589) :=
  ⟨testTri_ok 589 3167 38 0xdcdbc60ce1f563f8d34b0ce8ff3d1625f063592d6defc101da1a0ecf311630afb8ee8e38733242e68f9cf400ef22299c822a8956009d94cb4f598042d67d203cd708bfdd2342426db64b1c362c449408034af5d6eb9068abce46a9546871d6317705f506658e9e2563be3caf16927917f019fe43e432b1c1eb229e26547effbec78cbc5b25d1fed6a5e7873d843e891540f1ed988dfabc09fb595d13b2ddce929fab6f374edd7c7f966625955c762974d8a17bd551857cf61ae1b0e156566493f04c74c3364ac1224e6bea50fbd59bdef23592f31a98a64238b1adb6354a2c89ed480248e746074da816b816e403e3896794cd85b7d4c2be26cf7f84631723d9d97713af9e388122ec080f36568d0eca28b0126d204c73defd09386254ba2984feaa8629dd7d4208f277ffef90b7294605d05f0628c029411b3baac8786103a3caef8bfa20dcf8c3b81ca31979ab7d5bc28acfe07901762637133da34b665f4d49895834f9f025e29cd6c77ef5b70ef4570f0f0f60d12cae0b70f79a21a0a0867bd02ee449b8ae5ed56a371cc3f57510a2a8900c4e3d7ada4478a45d00954fd196e9ead86755359f0339182582765be8dcfba9e29cfcac081c802742ed330c9129b4f557c1abfe18600b7236358262b1d13afa69cbc0c04af3b466d906a5136e4f1e867c2f4579583c0edcc380e3c5062d6883e9f72282a890e0c9293b8cf463a47825be62d54a467e15171d65196a8efee8e5b77d11f7120d4dd57032cee6b2ae692c50b72c355fca30ebbf47e9c94cbe72431d1a0c680824b6cc994c6a0bf0a49670ba0c5cd6812ff54a40bc1f56e410555c698c22f337052a215df8b7300faa65927f6a82357a8bf714c675b67a243800757724a527aa3e043dfb5fc6f75b801b1c482836e4100a2378fab5f812d18aaf4417a893ca03a5bc803b3b56f45635ae1775d3a00c5b949d890f1bfd0fde1f75762bee7d3af3269ed4ea8095a21ddb179fb98f726d47e328282e394f7303837aa1ddcb6620e975efb121b069c1ff254a3104c3e094b822c77ef61aea552265edd4ab113ce1324eebac6b28891744cc0afd6a5c52979697857fece99afffde40b13b8b3488d959dc67eb97cb331188d3794d61c09da1f9ed656ea155deb6de07482dbebbccd3f3eba425373ac75e20de38785038082c2d0211e2c991c5cfd04e89034689fad06 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert590 : PLift (PrimeWitness 590) :=
  ⟨testTri_ok 590 21481 43 0x1305ccc8c1345e9ed38e16760bc9eb7a4f80c80290105f4a38eab918746ba6ddb162bf595b79cf25e094ed012e1d735ac1ee422a97af3651ee831531b09f4a3b7434eb3d8273308f9587fb65dc20958a5182e3379105a139283a3cf53498332eaa9f009c46583ac04235219acf169474fc6a2b7e6e7bcda29515217c857c78f6a760b88cf16f9630b76d32a90918210b9dd3381ad806da29ea81663acb08ded5e2dfa5ca4bed273f479fe954a5d73322c6b4c79f472d9f03e6c13e37768ae63d78eed1ef0c44569d2c7ddadac804ec984734e0340a34f7dafd4b8e457ccb11cd332b32a96ba74c32d689a7c2457812f2f5ddae159c6423be8e50acaefec2c37301ab1ded73e57c5d5e1889a64d7a3a91aa288361c670830b8203a6cca0c1e98057c88a78db964e6372b38559deeb51254c540875fe891626acfc509c37eb33f296b71251b597b3b144bacb8c245d7afe85ec91873ba5529f13bae92c9412e1c4bf0ce11a965585a0dffb3aba35e817abdb70306fe9f09b0ce3d0c770803747f645c048a75fbe757d6bab48214aee0292b113d985fc37e072e910495fdc653e41747a61068b86eafb1502e4fcfd684e86785f23c14d20c1cb8acb2f033d7d40459b47d55d88397709c9bc6d8dc6c27b76fd43b636ee830d98483a6bdc6aa967ccad30b0104eb01003e0f57be0ce62f40e1917721f1178a2e46396f4a0c6140561abe3b9ddfb082e0e215a71a68d962be42c394b1b8740b61fc0c1d392bc80d5f3d02a0c59d09af338254da6fb27cc02ec55f6aefbf01fe68431b17d286cbbfefe7be5dec4d6401d784ca25f430b8edc647f44896a4136fcaa5033e2dc623768bbdd8c61c53fc80a52a0baf0b12493b7d61c51a79ead334ac2edde2d0853ea61bca4c338ff58665c63c8228538a4e49381c1a17a7c5a32038d7b50d50a8f46f8b55d84c6c297ea8cff640c0a0abaa100e4b23087557c2fb841079e82486236d70cea0717c9f08d25356b20da9412d72f6319fe924992984450031408d67c71cf0f390b76b5a05abc348b3d6ad9e5b4ede65597fdb14e6e1a6a7c1a4f79f7222a7b51a804ff1058889ee11e2456d7574cb59abd2542935138faabaac73c174eb2dd59efc808fee75d68f41da29ffde00e04f074eaa5e9e87d898bd682db41d024fdadd1a3ec2b7c918d7d55862133749671cf3123c04abbbffbbf4777df760dcb1342be9f83b1387826fffadcb25bda1d1333a8093aea5d2091472409a87ba7aa37cc9d13882a36eb147e30b267092ada02ddd95d0d1ab249904a85fa34b85b22a8e044840ff11e2d06893974a6101798111ac5da6c671bd8fd4a651f872b299f9125339dac2f63bd3cac0585a003a850610224fb715af9e52227973897198fd7a52364b2999792f19846c88b0eda391ff6e113120429deff6a23e343cead08cb1d1b216ee728383f038db36c31b8ac93d903a3ead98aa87261f3c6b9737cf2ad8061ec2f8341a (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert591 : PLift (PrimeWitness 591) :=
  ⟨testTri_ok 591 631 33 0x19273d06ea69cf07d5add49b8dd3ad4bb612ce9e23ce3032af1214f980aa6288d8b416c425eec73d54c1295c164b1e9aa61bcaa22c092e236b15a00875bad37ff8fe5376a8245adad79ed3f44653b60268e357c6469e9022a99c56e0cdf1f31a8c39632cc97142276331e56a7a959d69e364b96fe918df53e767a9093e90bd7de3729a392e53d24ca5502396fe13a87a70f80673ccc7328a8ed6a30c43cb74846e49bb9a504ef4dac4709f748716e041e59a928778fa3df87b6e844494bce3710340a429fb797364c2a663c417e2fabf9e5beedad930a58cd77fe9c263aa15a27529881b7601bb0cd6d8c97289307ffc6be4f918fdc7ed85ebf5054dec1d0f88b736ed2db8507c7bd0f0b23fc42ab7944672f7039fb88b190377f80db3d99907001cc45a6538f48c7fc9df65afc43ca2ab81b86e4cae9d80223c852a148b3b34a5a0d97b90cabc710e2490943897f55dcc0a3c9cc96801873655ac55d416890b5cb935b628cbec801be1972e39d8a07d910d9fa38ad30c7bb674ef26a814b2657db7fdf4adebf6821229d5819b1d7e20705cc2ed95a337a948b1ae688b597beaf5ab0f10048f0544d4c70d65040abfd79b44a16d7f9ce5f86da2140bd23a5c8796f27fc651c3e5e9ec09b3ecb9cf716bce9233d03cfe2ba64e94509d10846ad5dd8a147ab8d39c980ad73673256467030aad1a015d5954a56ea8d57ad80eb7c700176d33d5c55ab4e44b2504f4524b73ccc9e5e8473534a6073ae6dd1834b9e921e7d6e3e5f18acb4a852c4dd437198a503699b6fca48317c3a58caf2e11abdfee5ef6a7d2b9966ac91293b5a25dfd879d7a62abbc16c2dbb9885bb666fb3cc45d195bd0b4bde033271a77300e4112ae63115d792ace1ba3c61f3d9377d47578aa072a1dfa6b670825748189b010957ef705152f398223f3657e5e15d27d596bf3f5190a4ed1c0668a1ad8dc6f85ee4 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert592 : PLift (PrimeWitness 592) :=
  ⟨testTri_ok 592 2531 37 0xbc42c6f7370ba355388a0b4231a86ae47462f3c1f15736402a5f8b97e0061d1d42ff7ddb2b67292741f3f4a4b716e2faccc0907c10d157f2369befcc9f399115d69577f7f535a158a3fe8b0990f117f4c24d8a17e77e336b877e7d2f593fc2cf16d50262bce609bc94e449954c53ab22e1e8c79b3d5032925c3ef30e97dcd1a97b5ab1f194504aa6be4b466fd650c75c6ed68c779804d8406dfc01c536a9288099974bf01ca27adb8b2e0448b1db0561bf8c0787f52eaa31b6d5be62151ec0e82d89537bd45442508e74412acd00d9f2c95d05f877eb0d650ee732eba6bd3aeb27c19606af198bc2796fbe26c2be8086b5acbac4bc375df2f32c1101f2c24974425fb414d02236e2c323c9003da7f0dc773343486029d6679be908aeb8a89ef18176feb64d9ba54fdae47b49e22ff6721de960a2fd77c18eda7758674667dccf0c139573825e77bf42e7520ec1f94186cb1413cc4cc8f5922f7cfd7f4cadd42832f9bdef5f5e84f225870ebbcda453ddc9bc3408b504d5326387717e90c18037abf82e62864503fbe57abf494a01a72916f73a8e928748478d6426dc1c7d3c3d950285a1e436b37348f92cb2635676b0b81fa1673e6356262b8464d1048e1418fe68cfa74c36f1fec29f0c92dc935b718cef6365b35e969f4a531814dbde96f54a3ea7d08429a860a55cf4c94d27131131e7ece20964a6977eee517fc62cbb21ebec14ed26b69424b05d9a9e2184aff89cfb5255fd73b40b41d4150bc76f7781a514ee36f28999038730523d1b8c7c11583650eb744c13c8f77ae352ad365245a6f3bae7e340ad31d3b8ada4d8283b246188297ff39e7dcda5f5ad9c150852a4e6cb0fc4540e20405c683db8b2eba303559d8542c77af171a67201d95f27b6a707a28bbfca56c1488526203a5c7c05ce2767268fac29f3e7d57399a0564c0dbdb62427cb7aa51bf3d0deda12f5e37ce230f5df7f607a89085ab45b7d70b67b17fccd6ccbc03718f8ab2c4e9a0ab2157568a492a79df452214024fe8aca1e473b0b30459ca72a06885f2a2296f68f01bcf035b2bb06786c1072f64c5c87fa3f0839d4e7ff7eda890c510b86ac2891166fe31635d95a29e0f8ccb2c03220acc2b23e69c150a3bcb6644b6d1a0e75afca208052a6bba160340ad4f34e2c5fa03a7bf92b2ae2 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert594 : PLift (PrimeWitness 594) :=
  ⟨testTri_ok 594 9859 41 0xfb9d4f4f0d042bfd96c148dd0319adccc553e7b49890412c73f39fd9c60a505a43e90bf4fc91cf9835db605e4a0528b2fb9cb2e270e10c50fc5114a29cc09f8ea45ef867380bccd49ee2260f0ee3298f9f58e06d8461838ff525805545e3a1606a6dea3a2bc1d15abebd2e987900cd17300ee645c00920a122761a4bdced9d6d0a44671ee4cd90f65eb292564d28877e937fe3c65ccb30e83b53c87eaf6d517a77bb8d91064640ff27c8568cbdc5aa2952f9b09fe784d80f59824d64f0e2d6004dc05e542a2fff05ded40a1fa7553d8b56da016cd87e2805a55aa1467d30453e877a1a8900367a3efc2d7e7a3c05511fedbaef1c450f95ededb23704820bd9d88b0e55c27c4e8c79ea9c470a69437124af6f8e9b53fd4dcb1ed7e0551ddc978cbda9ee2939237ca7c7708189ba18106e77ed23d944b4d469e2396588dfeec8b0cdc624d33b8ef9e2966ca959a4fe0bb6d95c7d0bce09b27860f73c2377d139274f51554c9af201cabc1ccbe64e6be66b59e7dbcde7e48ac2114392e3a1c2507028a6e700d633c72c1c8c81250e6e857bf14faa1fd3260192d52e8ba2221399c4620b00810472c86319f3ea026923648350c71e6e4d052fe483bff71e6f3ad1e177ddd77b6d95809f232003bc750dd056d820e59ca06757d73d6c83f1213cfa9bf57dd61f665295e9c6a454f9a1a5f50430adaeba84d66f777c2ac42169ef6831b075cfcda6144022e74a34e7af95d3ab7968bfcf98a8f176b7795acd0ae7d7ace9202650753d83b1968d35ba0fd4ef1c777afb9844ab2a48838e23eb3ac146eb81ddab8c1a6aa894548888a156bb0ad5e8ffe16810b229b9119070731fe24f85e08b4c60080386770b4b0f67391e9ffe072666ae8dcff7493164359253ee5a9cd4d2f78885f61371f1d55dc442f63aebe71d575839bc2a96790e844963107dbb12ad99cf9882c0b17de94b86d6351aa55adefe693346c36fa01e5ca5be5c8ff33ef8fdc415fc1da299234140ddcb149d884caa1fa2aed1fc48090c5a43e58a79363632771d899bdfd5e89d10af455346e204911922afed50de6f1a2e0e4fa7219927e766835cdb59701dcc57519b276b2b97f66254c61292c517f6e499089712b9c7f85f314e0cf31c16a51a63cd1739826411f6ba51a07ce07943746d3f8a7086491af8dfbf257e5a7a0e08f9e77028927d331fb418ae9b915fcc56c4763654043fa4ca81e959a4040f15ee907d63c36bec295b1aba853db5a0fe0fc9096a0dfaca9b1a5438263c3c61bb198fb952f5f3ec9f9652ed14b32790e42ae52807f94452ba5a0dc5229421d32321120be868b19f650e758ffdcef002e76d3de4e406400369e960a96f2096315be25be25440a963c4a9d948d001f2 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert595 : PLift (PrimeWitness 595) :=
  ⟨testTri_ok 595 41 25 0x31c86822e1b2b2f385ae701ca2cf7ce343360a63d190a408de762331080fcff6eb69984c52e80cd5f8555cd13ec4d2729e6146b273e6b51dff1fc34f5aee6fbcd67671008d92c9977eb5b9f7b142ea22bf399c40d31906b5eb986746e84f22bc98e59410d144f64a805f0fb3c58ad566e006aef70699ccc4b0ea1ee90cd038523591b459078212f1cea978d7e33e65788172d39b283b6ece8b6b1dad308e6fb8b396a9be45aff87b504c7cf8cec1d347932b048d2781a9a7a29cb1585b1656e84892c4b316dae550f68b8e9bc6c27c96ad5f48c88d4df87058dbdc78160e0c869727d0243157a1b0c366ab5ffe4f3e013cf0d43b89a0eae9fe62154e1073c34f584f5908013e781bd22383fa6a6a6ac3b48f6e89e10870612036743123d520763567757df99ed9310719907b0ae30f8f1c983d7938d1ff3d3fb0228566134593d7a5da08636df418ee09eb8afae619cca8933681dc67f1d1ece4b9cd1df810b5bd47458206b801c83cf68b4a9cad1ddb3a3635cb1aceff2e77af3e8edf27493beef5e981b6fcf87a62c0d81b50279 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert596 : PLift (PrimeWitness 596) :=
  ⟨testTri_ok 596 1607 36 0xb2439cd939fe6b18ac64f37bbb361d12e2b458dbd6df94c2372cf0014b15caa69316bfa65ba7791f2dc6ebca7de10bf2e1f889acb3f2e46d1e04eb34fab01c5896cafac64483cd8a0c815d55df54a716875b751ebd363e607a8ef395883feebe33ec7a36c866a7cb3ccd192cbd9f68aa46ce850bea91032ba1932ea916049bed23199016956945f0365307fef6e2a7bf4882609b34ab1c93f63c813983749fbbb3ca435a30b5f88e7ae34dc67dc857fde73017df34907b8b7d21881227f279a5467ed0a1464a24696931b9b5f7985f92ee44793ee88d1f79ce1a91136cf46f397b45acacc03245812c9e9ceb9ef114e175e7c8f7523a7f4837d40d8efdcc5280a1ad8faca955f7a0d78caf548f3b4c762b4ff15c106538798439c350c0de2d2df8120e89bb775030bba5841bbd1ff300fd91169c3f4a488ea8e43d0db77960c3bf9df651de90ccb14e30ae51e0218c90168d95fcb1f8cff71ac3d305a102491b8dd7c00accd30913ba32898daa2fc23c9ef12401d17f835052184848949bdbb88945b958a15a1ad39cb582dc5e74c0cef1286b93fe350be04bb6b4ca07a6b426f5cd4968620d54a4914c33647e396ebcf66e8a0813dd0f03ef61eed72af47c64cf982c7ee1856f87df23fe722389dfcd31df3372495040bd645a343a83aea1b40c1070e7b6f0882e64872f292d7751ab3d52d4eaeb0bf18cbf6c565da08f0282c770a626d9a7cad80cea1d2a05beea70ee871afcab9b8165da9774d68723228d83729955f0e6b9826b967916b206d69c72891403f1f1cdc226c69a94e7af9e6f62b1b8807ed0c63bb8e8299bd16c1a1917496f0d81fdd535b157252f4d5772c8aa2c138aaee48977cf17d3108a2da740ff861062bf0d991a01a8afa0ff5d1208749585dce116b1de310725ed4c7605c2edaf38c1aba6cac9992e73cbc414a0259ede3c8ebda02e9f9b17c8b627d1163618b34bef18e7889fbaa39014c4f2cb28ab5db932cf9f87324df6a79fb9682a801ca7e67872c8c9e06ad14b17db2e21a732929f0640bbf9fffbb6833b8d46d5bc099aa16a59fa6fcaea609147c8acd47f8d2f0ebcd594d16e9989b182659253233638e22c68eeaaaf24e (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert597 : PLift (PrimeWitness 597) :=
  ⟨testTri_ok 597 11839 41 0x133b7ea9d77646c1d9b1b39479d3c4b05d59cc369146d1e3d41aac25e493ac011695874241c62e6c1b305e4cb813532127f315c1c30e7ff41fc81f03962ff84fde5fa1270c5f50caa1aa5ceb3ef6c73ca198a07a306615642d3b5742f50e86864470861c1eca6bf59c9f47858113ccec74a57de2335a4e9e48fc561942e76163422b8c4f35d0871dba7eeaf7466503e9848ff5966ec30611f9effc857d2a89f66082ca9cbf403b9ba2aeff054ec6b3e9964da5065a03ac5193144650a13244a172cfe553a845751543a7c1d035c2c90d1a793f32a860296dcac896bbbbfee4e4b64643d79888a18bd247ded9ca8b7c5fa4e7da287e086fa89d658d59b2ef52ab54df0b349efd6a3be51ef73b03b9736efe66b0572cc94bc0f2e16de844ccf640b59be023abe884a7392760f4f4b2d97666c0620ce353d5f11cb0a01b4d96658245a381ef394c33494b74ad90e91ee96c136ec9a304dd596d98e2de68138a2839a2c9fc68cdd073e26bf201d5b3324c8a256b86b7eb5b139106f1f8aed4a7bcab46eed6221ef9ae59f0dc8f20701a692977fc134aa06df40c556baf9165321a34d19d2c17c1356cfbeac0ec271646eaf179435dd0e3f22cc3c2f1dec1c16599371388d1e38423c306582e8e619db37f2669fa24fecc781c1d1d79e17d703fb1107e9f48a6f602fb3ca8f20c27372e7601c45f71a442919b06f228114c91d79bcfd5b5e1de8c3dd6a5f954313eb9fd53c7dbe58633240e827c94f33ae2c9c7247b84a11d396d982fdc27760833fc0d0c8f0517222ae8dc0d64fc77d1548a2f3c9ab0f6251a90f67b54fcd0e3c9683d8fc322b29c760afccb5bbe82938a425bbdcc9fdded2b052110eabd03b62fd6d5b5b19abf2de547b136b9c1ed8c82e840a8ac5e4c23bd84859d7a6361d0780ae3ae2a2620397810b7fd84e48ab6e67c38d359c581abbad6e6da4e8d468de9de932fcbfade7084070aabaa242a27754654408a6efd015e3876760f664ec2cf3e127bce1fe2fc39f3ed198a8d0db14d9b598abce9cf0784f54dc65c479afe2a32f997704d319d6c9204a6dcd81d939ff6ba36655c60e06d7343a91fb8e373a72d3e2653927fe2f60a3e4566fb60fb65a117fd70580f6a108da7a4333988b2cee711686d17adcd2597631e27a2568773026f37c83366406f329bb80a16d6a5d5e23737b7b32506bf78b7f385397f308c20a70fbf91f9bc5d4829b45c87874411f12bbe76a7814fb7fcd3b7ae57b70296cf5c3fcc565899dfbaf64e5e65120d59e5fe3ba7605ec079e4331bc74641e95d246f2a2ea12c79d9c4cf67e913066dec4d94bc02413587ed5accee1a92ceae87389379b155d4a0300ca75d6e4b8ec5cb234533713c59c51ff49d5b584372932d125000ac572c434675a1477755ecf50828605f2fe42c (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert598 : PLift (PrimeWitness 598) :=
  ⟨testTri_ok 598 14867 42 0x266f9e69879e186381f92ca97557787b96e158cdeaff327ef9eeff05b45f5cdbd78aaa081991725ce56ecb5e32c3beee22f262f2937365040698793244abf4b801edf213c5ee591fca3ad2e27d5ae460d7368e71f80ba74dc9258e45ebaafa2e3f21b987f310be58c94f6d98140eaea66588bb7eb8c7f0b69d45792c8ab583bf617a75855256b49d507309fad49bf47925fb2079652284d1dda36067f1bc2cee00adec77b9ecf20a0b19b92570380851393362fc5313acfb246aa927ef0e7c318ab4a296abf4ac3f2dc165e6d66f48df5a9b342c54368e905d5739ec1d2304e64e5b0efa131942d2ce9d774e4752c36373dcd0edd7116db001258881180972dc665f8afd63a0702794dbd2b4bef5a99e4efb3b49b16e3724b43efec3568ec266d7304f10581e51318404e9c8e4d9b53bc31430651e11b61dec67b649dee881a95c22a3198374281fb9d4bd77f7fdb6233c2bd5cbce7bb7ce1d6821271acb9d5d66e2838f458b011ba536a118d377d2001b747d8f86c09a549f17f98b1766ca040fcde548146a1f81925faaa7a62ed5c1d2935d0597af02172f5e6fc5811dec1da10a19642a76a39dd0fa8d35c91e1940eded245ea628e6d387111c687ee3d24343cefa9a95fa6be9d43c849bafc9ae2a6674780f9b35a616f29cbacddcc5646fd9e563a72ef14088840e55cc4621f0ae30f955d383e7438e4cf65b905959aa713c2911e85e5253254822ebe7711c2a02ba9e0ef426af356ee03fb75dca19210b64b36758c5e38a46d4c5706b26b94708d2dba281a75c81ef3496b2b04c848d9315b240cab0981d7fd1ada04f04fa2dfe07af8f62fe2b5ee4240eee32fab4d9a6b089e0bd9efa1703de4c2b337c6621b78a629985ff4f45770e43182388deb997027c24d1c9397cb0cec1361249c471ee42a21a78081c67db2c7748527060e5d1e5d30fe8969a562595f40080e374bcaaf7d0594075803fe8d02c9a32c96e2a8bffd32d437d413f13a502336cb6a1239f13c60f02a2931af2c2882c04bc8c3935f51a1bd6449cc54ecfae8ce1ad5904000415e56507c10305180170a55955579fb30ae73a6605c75ebc77ccbbd3220fdcfd744b228de269e91c4785e7b12fed82bf25e7018f9e422564f5c23533a6b17cde1ce4c14a963aad4239a0cde893060d78c164b0cf26614154575b3b276300e2c08bc44487ad6e9e1f976b6c5cabbcc3b4030f3ebee44dab86a441b035d9f426e91560c2613698541d87fddfcd3abd65f12588b15485b90f9dd26484eb4aeaad2c5ffda91b6fe1b65828aa2e51bda1be6eec2e27e75675f4428eb9d2e465597ca4b91631579a5dcbf2ede3ac6a91ea70877d854007af3a10fdccc7f331f9338651d9ef6549b0b02242de9a7fe1161dad7657c095e6d73eb9732800483121b0f37965a30c830e83f23ae05395321f7ee73aecb01dbe0df030b98d6d26 (by decide +kernel)⟩

set_option maxRecDepth 48000 in
set_option maxHeartbeats 0 in
def cert600 : PLift (PrimeWitness 600) :=
  ⟨testTri_ok 600 1367 35 0x1caf69d7f42359b530a881427a766b2d8dab409d501855584082405727c0a575a8f84ff4c88fee8eee782770b1bf46b284b5f67bd33cb2489597bf6ad35ddf817140b56dd51e0ac8b45e8103312af0c78a80a185b9403960b1859344d16e23080ecef56fce6d0012db581aef1d1f63aacdcfbfe22e7dfcbe20cb9a83c2f28851e6430868c79d151983bc1f2a628d1bcb698e1714d5e677df5cdbce18bb80df45c54342b1a438409db57b7313c1440d7cb7871a8624cfa4408b6b65eefe9b43792282638a8e1e7b9d4c19fad723211ac4cf245115ece9b912d53dfa037ed8bbd3d4af01375720753ac85d8d531194187caae8e9e305a9eccef9edbc4d78a3c6e75444be16d730aff45c9b7261e9c3b0d207a1572864c4db190952450aad17e048bc7c015b64f01abfca5e1a5ae5569d63a5bb6cd60f185001d503a5511d1d7d19f19db19d7a22758ee677037ffce393b68cd71a7576e43016eddb6136baffb0ac3ae95b4f34d1f15f56e26e62cf100e17a79923ac9b598e2961e39d70f31e4cbeb2f9c13009fe7dcdd9b6991b788fe35f3d7ac38dfeb48e21978c076b9d1c17c7038e7bc6dae14e549a1966880feb4ccd93e267d9552425a97a475c1b13486f03110eda70fa930366468a115b533d77358da8ea52232995aa296706f88db25f655833b40e9b0a912bdf3fa120204fc15230bbbe02be6885bc8e51ac4ab8c8f048552ffbf59dd8755f4fedebbbc54856751c4d1983d960dd6847508761bd413933dec6b94da9c6e5627bef5b2dcb14d617c57d1fe7dce44ac90c7c7e7eef70e0000b37c2870bdc6106a18c5779e179f39f7d29601410426c7c3a2b98e4fad1c151e4a51575d5d9b8b5b16a166ebf104d801c6e9c5f40c40ecbc595749094b665500b11f185033e8cf409bf9347e1b2eb7d0793a0189bfdb5992ebd58ddb8420b515985c6981124fd47885b54555906d0f021a3ea89d73c4ca4abddd24705a3dd11a33623f4a777ce9cabd5dca163c0d6650814accd7cf69940e31e1b518e6fb4cd528baabc0e906df001396d93c5a0996d80346023e4879e2e4c7de67b4ef54fccfd87fa8c35520231fed0289de66 (by decide +kernel)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complete : SpanOK 301 600 :=
(@joinOK 301 450 600
(@joinOK 301 375 450
(@joinOK 301 338 375
(@joinOK 301 319 338
(@joinOK 301 310 319
(@joinOK 301 305 310
(@joinOK 301 303 305
(@joinOK 301 302 303
(@joinOK 301 301 302
(singleOK 301 (ofWitness cert301.down))
(singleOK 302 (ofWitness cert302.down)))
(singleOK 303 (ofWitness cert303.down)))
(@joinOK 304 304 305
(singleOK 304 (ofWitness cert304.down))
(singleOK 305 (ofWitness cert305.down))))
(@joinOK 306 308 310
(@joinOK 306 307 308
(@joinOK 306 306 307
(singleOK 306 (ofWitness cert306.down))
(singleOK 307 (ofPower 307 307 1 (by decide +kernel))))
(singleOK 308 (ofWitness cert308.down)))
(@joinOK 309 309 310
(singleOK 309 (ofWitness cert309.down))
(singleOK 310 (ofWitness cert310.down)))))
(@joinOK 311 315 319
(@joinOK 311 313 315
(@joinOK 311 312 313
(@joinOK 311 311 312
(singleOK 311 (ofPower 311 311 1 (by decide +kernel)))
(singleOK 312 (ofWitness cert312.down)))
(singleOK 313 (ofPower 313 313 1 (by decide +kernel))))
(@joinOK 314 314 315
(singleOK 314 (ofWitness cert314.down))
(singleOK 315 (ofWitness cert315.down))))
(@joinOK 316 317 319
(@joinOK 316 316 317
(singleOK 316 (ofWitness cert316.down))
(singleOK 317 (ofPower 317 317 1 (by decide +kernel))))
(@joinOK 318 318 319
(singleOK 318 (ofWitness cert318.down))
(singleOK 319 (ofWitness cert319.down))))))
(@joinOK 320 329 338
(@joinOK 320 324 329
(@joinOK 320 322 324
(@joinOK 320 321 322
(@joinOK 320 320 321
(singleOK 320 (ofWitness cert320.down))
(singleOK 321 (ofWitness cert321.down)))
(singleOK 322 (ofWitness cert322.down)))
(@joinOK 323 323 324
(singleOK 323 (ofWitness cert323.down))
(singleOK 324 (ofWitness cert324.down))))
(@joinOK 325 327 329
(@joinOK 325 326 327
(@joinOK 325 325 326
(singleOK 325 (ofWitness cert325.down))
(singleOK 326 (ofWitness cert326.down)))
(singleOK 327 (ofWitness cert327.down)))
(@joinOK 328 328 329
(singleOK 328 (ofWitness cert328.down))
(singleOK 329 (ofWitness cert329.down)))))
(@joinOK 330 334 338
(@joinOK 330 332 334
(@joinOK 330 331 332
(@joinOK 330 330 331
(singleOK 330 (ofWitness cert330.down))
(singleOK 331 (ofPower 331 331 1 (by decide +kernel))))
(singleOK 332 (ofWitness cert332.down)))
(@joinOK 333 333 334
(singleOK 333 (ofWitness cert333.down))
(singleOK 334 (ofWitness cert334.down))))
(@joinOK 335 336 338
(@joinOK 335 335 336
(singleOK 335 (ofWitness cert335.down))
(singleOK 336 (ofWitness cert336.down)))
(@joinOK 337 337 338
(singleOK 337 (ofPower 337 337 1 (by decide +kernel)))
(singleOK 338 (ofWitness cert338.down)))))))
(@joinOK 339 357 375
(@joinOK 339 348 357
(@joinOK 339 343 348
(@joinOK 339 341 343
(@joinOK 339 340 341
(@joinOK 339 339 340
(singleOK 339 (ofWitness cert339.down))
(singleOK 340 (ofWitness cert340.down)))
(singleOK 341 (ofWitness cert341.down)))
(@joinOK 342 342 343
(singleOK 342 (ofWitness cert342.down))
(singleOK 343 (ofPower 343 7 3 (by decide +kernel)))))
(@joinOK 344 346 348
(@joinOK 344 345 346
(@joinOK 344 344 345
(singleOK 344 (ofWitness cert344.down))
(singleOK 345 (ofWitness cert345.down)))
(singleOK 346 (ofWitness cert346.down)))
(@joinOK 347 347 348
(singleOK 347 (ofPower 347 347 1 (by decide +kernel)))
(singleOK 348 (ofWitness cert348.down)))))
(@joinOK 349 353 357
(@joinOK 349 351 353
(@joinOK 349 350 351
(@joinOK 349 349 350
(singleOK 349 (ofPower 349 349 1 (by decide +kernel)))
(singleOK 350 (ofWitness cert350.down)))
(singleOK 351 (ofWitness cert351.down)))
(@joinOK 352 352 353
(singleOK 352 (ofWitness cert352.down))
(singleOK 353 (ofPower 353 353 1 (by decide +kernel)))))
(@joinOK 354 355 357
(@joinOK 354 354 355
(singleOK 354 (ofWitness cert354.down))
(singleOK 355 (ofWitness cert355.down)))
(@joinOK 356 356 357
(singleOK 356 (ofWitness cert356.down))
(singleOK 357 (ofWitness cert357.down))))))
(@joinOK 358 366 375
(@joinOK 358 362 366
(@joinOK 358 360 362
(@joinOK 358 359 360
(@joinOK 358 358 359
(singleOK 358 (ofWitness cert358.down))
(singleOK 359 (ofPower 359 359 1 (by decide +kernel))))
(singleOK 360 (ofWitness cert360.down)))
(@joinOK 361 361 362
(singleOK 361 (ofPower 361 19 2 (by decide +kernel)))
(singleOK 362 (ofWitness cert362.down))))
(@joinOK 363 364 366
(@joinOK 363 363 364
(singleOK 363 (ofWitness cert363.down))
(singleOK 364 (ofWitness cert364.down)))
(@joinOK 365 365 366
(singleOK 365 (ofWitness cert365.down))
(singleOK 366 (ofWitness cert366.down)))))
(@joinOK 367 371 375
(@joinOK 367 369 371
(@joinOK 367 368 369
(@joinOK 367 367 368
(singleOK 367 (ofPower 367 367 1 (by decide +kernel)))
(singleOK 368 (ofWitness cert368.down)))
(singleOK 369 (ofWitness cert369.down)))
(@joinOK 370 370 371
(singleOK 370 (ofWitness cert370.down))
(singleOK 371 (ofWitness cert371.down))))
(@joinOK 372 373 375
(@joinOK 372 372 373
(singleOK 372 (ofWitness cert372.down))
(singleOK 373 (ofPower 373 373 1 (by decide +kernel))))
(@joinOK 374 374 375
(singleOK 374 (ofWitness cert374.down))
(singleOK 375 (ofWitness cert375.down))))))))
(@joinOK 376 413 450
(@joinOK 376 394 413
(@joinOK 376 385 394
(@joinOK 376 380 385
(@joinOK 376 378 380
(@joinOK 376 377 378
(@joinOK 376 376 377
(singleOK 376 (ofWitness cert376.down))
(singleOK 377 (ofWitness cert377.down)))
(singleOK 378 (ofWitness cert378.down)))
(@joinOK 379 379 380
(singleOK 379 (ofPower 379 379 1 (by decide +kernel)))
(singleOK 380 (ofWitness cert380.down))))
(@joinOK 381 383 385
(@joinOK 381 382 383
(@joinOK 381 381 382
(singleOK 381 (ofWitness cert381.down))
(singleOK 382 (ofWitness cert382.down)))
(singleOK 383 (ofPower 383 383 1 (by decide +kernel))))
(@joinOK 384 384 385
(singleOK 384 (ofWitness cert384.down))
(singleOK 385 (ofWitness cert385.down)))))
(@joinOK 386 390 394
(@joinOK 386 388 390
(@joinOK 386 387 388
(@joinOK 386 386 387
(singleOK 386 (ofWitness cert386.down))
(singleOK 387 (ofWitness cert387.down)))
(singleOK 388 (ofWitness cert388.down)))
(@joinOK 389 389 390
(singleOK 389 (ofPower 389 389 1 (by decide +kernel)))
(singleOK 390 (ofWitness cert390.down))))
(@joinOK 391 392 394
(@joinOK 391 391 392
(singleOK 391 (ofWitness cert391.down))
(singleOK 392 (ofWitness cert392.down)))
(@joinOK 393 393 394
(singleOK 393 (ofWitness cert393.down))
(singleOK 394 (ofWitness cert394.down))))))
(@joinOK 395 404 413
(@joinOK 395 399 404
(@joinOK 395 397 399
(@joinOK 395 396 397
(@joinOK 395 395 396
(singleOK 395 (ofWitness cert395.down))
(singleOK 396 (ofWitness cert396.down)))
(singleOK 397 (ofPower 397 397 1 (by decide +kernel))))
(@joinOK 398 398 399
(singleOK 398 (ofWitness cert398.down))
(singleOK 399 (ofWitness cert399.down))))
(@joinOK 400 402 404
(@joinOK 400 401 402
(@joinOK 400 400 401
(singleOK 400 (ofWitness cert400.down))
(singleOK 401 (ofPower 401 401 1 (by decide +kernel))))
(singleOK 402 (ofWitness cert402.down)))
(@joinOK 403 403 404
(singleOK 403 (ofWitness cert403.down))
(singleOK 404 (ofWitness cert404.down)))))
(@joinOK 405 409 413
(@joinOK 405 407 409
(@joinOK 405 406 407
(@joinOK 405 405 406
(singleOK 405 (ofWitness cert405.down))
(singleOK 406 (ofWitness cert406.down)))
(singleOK 407 (ofWitness cert407.down)))
(@joinOK 408 408 409
(singleOK 408 (ofWitness cert408.down))
(singleOK 409 (ofPower 409 409 1 (by decide +kernel)))))
(@joinOK 410 411 413
(@joinOK 410 410 411
(singleOK 410 (ofWitness cert410.down))
(singleOK 411 (ofWitness cert411.down)))
(@joinOK 412 412 413
(singleOK 412 (ofWitness cert412.down))
(singleOK 413 (ofWitness cert413.down)))))))
(@joinOK 414 432 450
(@joinOK 414 423 432
(@joinOK 414 418 423
(@joinOK 414 416 418
(@joinOK 414 415 416
(@joinOK 414 414 415
(singleOK 414 (ofWitness cert414.down))
(singleOK 415 (ofWitness cert415.down)))
(singleOK 416 (ofWitness cert416.down)))
(@joinOK 417 417 418
(singleOK 417 (ofWitness cert417.down))
(singleOK 418 (ofWitness cert418.down))))
(@joinOK 419 421 423
(@joinOK 419 420 421
(@joinOK 419 419 420
(singleOK 419 (ofPower 419 419 1 (by decide +kernel)))
(singleOK 420 (ofWitness cert420.down)))
(singleOK 421 (ofPower 421 421 1 (by decide +kernel))))
(@joinOK 422 422 423
(singleOK 422 (ofWitness cert422.down))
(singleOK 423 (ofWitness cert423.down)))))
(@joinOK 424 428 432
(@joinOK 424 426 428
(@joinOK 424 425 426
(@joinOK 424 424 425
(singleOK 424 (ofWitness cert424.down))
(singleOK 425 (ofWitness cert425.down)))
(singleOK 426 (ofWitness cert426.down)))
(@joinOK 427 427 428
(singleOK 427 (ofWitness cert427.down))
(singleOK 428 (ofWitness cert428.down))))
(@joinOK 429 430 432
(@joinOK 429 429 430
(singleOK 429 (ofWitness cert429.down))
(singleOK 430 (ofWitness cert430.down)))
(@joinOK 431 431 432
(singleOK 431 (ofPower 431 431 1 (by decide +kernel)))
(singleOK 432 (ofWitness cert432.down))))))
(@joinOK 433 441 450
(@joinOK 433 437 441
(@joinOK 433 435 437
(@joinOK 433 434 435
(@joinOK 433 433 434
(singleOK 433 (ofPower 433 433 1 (by decide +kernel)))
(singleOK 434 (ofWitness cert434.down)))
(singleOK 435 (ofWitness cert435.down)))
(@joinOK 436 436 437
(singleOK 436 (ofWitness cert436.down))
(singleOK 437 (ofWitness cert437.down))))
(@joinOK 438 439 441
(@joinOK 438 438 439
(singleOK 438 (ofWitness cert438.down))
(singleOK 439 (ofPower 439 439 1 (by decide +kernel))))
(@joinOK 440 440 441
(singleOK 440 (ofWitness cert440.down))
(singleOK 441 (ofWitness cert441.down)))))
(@joinOK 442 446 450
(@joinOK 442 444 446
(@joinOK 442 443 444
(@joinOK 442 442 443
(singleOK 442 (ofWitness cert442.down))
(singleOK 443 (ofPower 443 443 1 (by decide +kernel))))
(singleOK 444 (ofWitness cert444.down)))
(@joinOK 445 445 446
(singleOK 445 (ofWitness cert445.down))
(singleOK 446 (ofWitness cert446.down))))
(@joinOK 447 448 450
(@joinOK 447 447 448
(singleOK 447 (ofWitness cert447.down))
(singleOK 448 (ofWitness cert448.down)))
(@joinOK 449 449 450
(singleOK 449 (ofPower 449 449 1 (by decide +kernel)))
(singleOK 450 (ofWitness cert450.down)))))))))
(@joinOK 451 525 600
(@joinOK 451 488 525
(@joinOK 451 469 488
(@joinOK 451 460 469
(@joinOK 451 455 460
(@joinOK 451 453 455
(@joinOK 451 452 453
(@joinOK 451 451 452
(singleOK 451 (ofWitness cert451.down))
(singleOK 452 (ofWitness cert452.down)))
(singleOK 453 (ofWitness cert453.down)))
(@joinOK 454 454 455
(singleOK 454 (ofWitness cert454.down))
(singleOK 455 (ofWitness cert455.down))))
(@joinOK 456 458 460
(@joinOK 456 457 458
(@joinOK 456 456 457
(singleOK 456 (ofWitness cert456.down))
(singleOK 457 (ofPower 457 457 1 (by decide +kernel))))
(singleOK 458 (ofWitness cert458.down)))
(@joinOK 459 459 460
(singleOK 459 (ofWitness cert459.down))
(singleOK 460 (ofWitness cert460.down)))))
(@joinOK 461 465 469
(@joinOK 461 463 465
(@joinOK 461 462 463
(@joinOK 461 461 462
(singleOK 461 (ofPower 461 461 1 (by decide +kernel)))
(singleOK 462 (ofWitness cert462.down)))
(singleOK 463 (ofPower 463 463 1 (by decide +kernel))))
(@joinOK 464 464 465
(singleOK 464 (ofWitness cert464.down))
(singleOK 465 (ofWitness cert465.down))))
(@joinOK 466 467 469
(@joinOK 466 466 467
(singleOK 466 (ofWitness cert466.down))
(singleOK 467 (ofPower 467 467 1 (by decide +kernel))))
(@joinOK 468 468 469
(singleOK 468 (ofWitness cert468.down))
(singleOK 469 (ofWitness cert469.down))))))
(@joinOK 470 479 488
(@joinOK 470 474 479
(@joinOK 470 472 474
(@joinOK 470 471 472
(@joinOK 470 470 471
(singleOK 470 (ofWitness cert470.down))
(singleOK 471 (ofWitness cert471.down)))
(singleOK 472 (ofWitness cert472.down)))
(@joinOK 473 473 474
(singleOK 473 (ofWitness cert473.down))
(singleOK 474 (ofWitness cert474.down))))
(@joinOK 475 477 479
(@joinOK 475 476 477
(@joinOK 475 475 476
(singleOK 475 (ofWitness cert475.down))
(singleOK 476 (ofWitness cert476.down)))
(singleOK 477 (ofWitness cert477.down)))
(@joinOK 478 478 479
(singleOK 478 (ofWitness cert478.down))
(singleOK 479 (ofPower 479 479 1 (by decide +kernel))))))
(@joinOK 480 484 488
(@joinOK 480 482 484
(@joinOK 480 481 482
(@joinOK 480 480 481
(singleOK 480 (ofWitness cert480.down))
(singleOK 481 (ofWitness cert481.down)))
(singleOK 482 (ofWitness cert482.down)))
(@joinOK 483 483 484
(singleOK 483 (ofWitness cert483.down))
(singleOK 484 (ofWitness cert484.down))))
(@joinOK 485 486 488
(@joinOK 485 485 486
(singleOK 485 (ofWitness cert485.down))
(singleOK 486 (ofWitness cert486.down)))
(@joinOK 487 487 488
(singleOK 487 (ofPower 487 487 1 (by decide +kernel)))
(singleOK 488 (ofWitness cert488.down)))))))
(@joinOK 489 507 525
(@joinOK 489 498 507
(@joinOK 489 493 498
(@joinOK 489 491 493
(@joinOK 489 490 491
(@joinOK 489 489 490
(singleOK 489 (ofWitness cert489.down))
(singleOK 490 (ofWitness cert490.down)))
(singleOK 491 (ofPower 491 491 1 (by decide +kernel))))
(@joinOK 492 492 493
(singleOK 492 (ofWitness cert492.down))
(singleOK 493 (ofWitness cert493.down))))
(@joinOK 494 496 498
(@joinOK 494 495 496
(@joinOK 494 494 495
(singleOK 494 (ofWitness cert494.down))
(singleOK 495 (ofWitness cert495.down)))
(singleOK 496 (ofWitness cert496.down)))
(@joinOK 497 497 498
(singleOK 497 (ofWitness cert497.down))
(singleOK 498 (ofWitness cert498.down)))))
(@joinOK 499 503 507
(@joinOK 499 501 503
(@joinOK 499 500 501
(@joinOK 499 499 500
(singleOK 499 (ofPower 499 499 1 (by decide +kernel)))
(singleOK 500 (ofWitness cert500.down)))
(singleOK 501 (ofWitness cert501.down)))
(@joinOK 502 502 503
(singleOK 502 (ofWitness cert502.down))
(singleOK 503 (ofPower 503 503 1 (by decide +kernel)))))
(@joinOK 504 505 507
(@joinOK 504 504 505
(singleOK 504 (ofWitness cert504.down))
(singleOK 505 (ofWitness cert505.down)))
(@joinOK 506 506 507
(singleOK 506 (ofWitness cert506.down))
(singleOK 507 (ofWitness cert507.down))))))
(@joinOK 508 516 525
(@joinOK 508 512 516
(@joinOK 508 510 512
(@joinOK 508 509 510
(@joinOK 508 508 509
(singleOK 508 (ofWitness cert508.down))
(singleOK 509 (ofPower 509 509 1 (by decide +kernel))))
(singleOK 510 (ofWitness cert510.down)))
(@joinOK 511 511 512
(singleOK 511 (ofWitness cert511.down))
(singleOK 512 (ofPower 512 2 9 (by decide +kernel)))))
(@joinOK 513 514 516
(@joinOK 513 513 514
(singleOK 513 (ofWitness cert513.down))
(singleOK 514 (ofWitness cert514.down)))
(@joinOK 515 515 516
(singleOK 515 (ofWitness cert515.down))
(singleOK 516 (ofWitness cert516.down)))))
(@joinOK 517 521 525
(@joinOK 517 519 521
(@joinOK 517 518 519
(@joinOK 517 517 518
(singleOK 517 (ofWitness cert517.down))
(singleOK 518 (ofWitness cert518.down)))
(singleOK 519 (ofWitness cert519.down)))
(@joinOK 520 520 521
(singleOK 520 (ofWitness cert520.down))
(singleOK 521 (ofPower 521 521 1 (by decide +kernel)))))
(@joinOK 522 523 525
(@joinOK 522 522 523
(singleOK 522 (ofWitness cert522.down))
(singleOK 523 (ofPower 523 523 1 (by decide +kernel))))
(@joinOK 524 524 525
(singleOK 524 (ofWitness cert524.down))
(singleOK 525 (ofWitness cert525.down))))))))
(@joinOK 526 563 600
(@joinOK 526 544 563
(@joinOK 526 535 544
(@joinOK 526 530 535
(@joinOK 526 528 530
(@joinOK 526 527 528
(@joinOK 526 526 527
(singleOK 526 (ofWitness cert526.down))
(singleOK 527 (ofWitness cert527.down)))
(singleOK 528 (ofWitness cert528.down)))
(@joinOK 529 529 530
(singleOK 529 (ofPower 529 23 2 (by decide +kernel)))
(singleOK 530 (ofWitness cert530.down))))
(@joinOK 531 533 535
(@joinOK 531 532 533
(@joinOK 531 531 532
(singleOK 531 (ofWitness cert531.down))
(singleOK 532 (ofWitness cert532.down)))
(singleOK 533 (ofWitness cert533.down)))
(@joinOK 534 534 535
(singleOK 534 (ofWitness cert534.down))
(singleOK 535 (ofWitness cert535.down)))))
(@joinOK 536 540 544
(@joinOK 536 538 540
(@joinOK 536 537 538
(@joinOK 536 536 537
(singleOK 536 (ofWitness cert536.down))
(singleOK 537 (ofWitness cert537.down)))
(singleOK 538 (ofWitness cert538.down)))
(@joinOK 539 539 540
(singleOK 539 (ofWitness cert539.down))
(singleOK 540 (ofWitness cert540.down))))
(@joinOK 541 542 544
(@joinOK 541 541 542
(singleOK 541 (ofPower 541 541 1 (by decide +kernel)))
(singleOK 542 (ofWitness cert542.down)))
(@joinOK 543 543 544
(singleOK 543 (ofWitness cert543.down))
(singleOK 544 (ofWitness cert544.down))))))
(@joinOK 545 554 563
(@joinOK 545 549 554
(@joinOK 545 547 549
(@joinOK 545 546 547
(@joinOK 545 545 546
(singleOK 545 (ofWitness cert545.down))
(singleOK 546 (ofWitness cert546.down)))
(singleOK 547 (ofPower 547 547 1 (by decide +kernel))))
(@joinOK 548 548 549
(singleOK 548 (ofWitness cert548.down))
(singleOK 549 (ofWitness cert549.down))))
(@joinOK 550 552 554
(@joinOK 550 551 552
(@joinOK 550 550 551
(singleOK 550 (ofWitness cert550.down))
(singleOK 551 (ofWitness cert551.down)))
(singleOK 552 (ofWitness cert552.down)))
(@joinOK 553 553 554
(singleOK 553 (ofWitness cert553.down))
(singleOK 554 (ofWitness cert554.down)))))
(@joinOK 555 559 563
(@joinOK 555 557 559
(@joinOK 555 556 557
(@joinOK 555 555 556
(singleOK 555 (ofWitness cert555.down))
(singleOK 556 (ofWitness cert556.down)))
(singleOK 557 (ofPower 557 557 1 (by decide +kernel))))
(@joinOK 558 558 559
(singleOK 558 (ofWitness cert558.down))
(singleOK 559 (ofWitness cert559.down))))
(@joinOK 560 561 563
(@joinOK 560 560 561
(singleOK 560 (ofWitness cert560.down))
(singleOK 561 (ofWitness cert561.down)))
(@joinOK 562 562 563
(singleOK 562 (ofWitness cert562.down))
(singleOK 563 (ofPower 563 563 1 (by decide +kernel))))))))
(@joinOK 564 582 600
(@joinOK 564 573 582
(@joinOK 564 568 573
(@joinOK 564 566 568
(@joinOK 564 565 566
(@joinOK 564 564 565
(singleOK 564 (ofWitness cert564.down))
(singleOK 565 (ofWitness cert565.down)))
(singleOK 566 (ofWitness cert566.down)))
(@joinOK 567 567 568
(singleOK 567 (ofWitness cert567.down))
(singleOK 568 (ofWitness cert568.down))))
(@joinOK 569 571 573
(@joinOK 569 570 571
(@joinOK 569 569 570
(singleOK 569 (ofPower 569 569 1 (by decide +kernel)))
(singleOK 570 (ofWitness cert570.down)))
(singleOK 571 (ofPower 571 571 1 (by decide +kernel))))
(@joinOK 572 572 573
(singleOK 572 (ofWitness cert572.down))
(singleOK 573 (ofWitness cert573.down)))))
(@joinOK 574 578 582
(@joinOK 574 576 578
(@joinOK 574 575 576
(@joinOK 574 574 575
(singleOK 574 (ofWitness cert574.down))
(singleOK 575 (ofWitness cert575.down)))
(singleOK 576 (ofWitness cert576.down)))
(@joinOK 577 577 578
(singleOK 577 (ofPower 577 577 1 (by decide +kernel)))
(singleOK 578 (ofWitness cert578.down))))
(@joinOK 579 580 582
(@joinOK 579 579 580
(singleOK 579 (ofWitness cert579.down))
(singleOK 580 (ofWitness cert580.down)))
(@joinOK 581 581 582
(singleOK 581 (ofWitness cert581.down))
(singleOK 582 (ofWitness cert582.down))))))
(@joinOK 583 591 600
(@joinOK 583 587 591
(@joinOK 583 585 587
(@joinOK 583 584 585
(@joinOK 583 583 584
(singleOK 583 (ofWitness cert583.down))
(singleOK 584 (ofWitness cert584.down)))
(singleOK 585 (ofWitness cert585.down)))
(@joinOK 586 586 587
(singleOK 586 (ofWitness cert586.down))
(singleOK 587 (ofPower 587 587 1 (by decide +kernel)))))
(@joinOK 588 589 591
(@joinOK 588 588 589
(singleOK 588 (ofWitness cert588.down))
(singleOK 589 (ofWitness cert589.down)))
(@joinOK 590 590 591
(singleOK 590 (ofWitness cert590.down))
(singleOK 591 (ofWitness cert591.down)))))
(@joinOK 592 596 600
(@joinOK 592 594 596
(@joinOK 592 593 594
(@joinOK 592 592 593
(singleOK 592 (ofWitness cert592.down))
(singleOK 593 (ofPower 593 593 1 (by decide +kernel))))
(singleOK 594 (ofWitness cert594.down)))
(@joinOK 595 595 596
(singleOK 595 (ofWitness cert595.down))
(singleOK 596 (ofWitness cert596.down))))
(@joinOK 597 598 600
(@joinOK 597 597 598
(singleOK 597 (ofWitness cert597.down))
(singleOK 598 (ofWitness cert598.down)))
(@joinOK 599 599 600
(singleOK 599 (ofPower 599 599 1 (by decide +kernel)))
(singleOK 600 (ofWitness cert600.down))))))))))

end CubeOakleyMo383495

theorem OMA.solution : OMA.R_mo_383495_R1_H2_R1_H2_R1.H1 := by
  intro n hl hh
  exact CubeOakleyMo383495.complete n hl hh
