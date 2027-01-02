import OMAReductions.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- At E the reflected value has just two possible ancestors two layers back.
-- Either one forces a return to 2 because the two surviving arms merge.
-- Compare the complementary-pair method in aiXiv 2612.11438.
namespace OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
open OMA.S_oeis_a177356 (rumorSeq)
open OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1 (keep_zero strict next_value)

-- Restart at the return layer, with no dependence on the earlier trajectory
-- in the termination goal.
def H1 : Prop :=
  ∀ a v u k E y : Nat, 10 ≤ a → a%2=0 → v < 4*a → v%8=6 →
    (v ≤ a ∨ (a%8=0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8=4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u=4*a+u+4 →
    let n := 4*a
    let M := n+E
    let L := n+2*k
    let Z := rumorSeq 2 n
    let z := fun w => Z w (2*k)
    u+2 < E → E ≤ 2*k → E%8=0 → L%8=0 →
    M%32≠16 → (∀ d ≤ E, 2 ≤ d → d%2=0 → ¬ 2^(d+1) ∣ M-d) →
    (∀ d ≤ L, ∀ q ≤ L, d%8=0 → L≠d+16*2^d+32*2^d*q) →
    (∃ r < n, r%2=0 ∧ Z r E=0 ∧
      4*Z r (E-2)=M) →
    y < L+2 → y%8=6 → z v≠0 →
    (∃ w < n, w%2=0 ∧ z w≠0 ∧ z w≠z v) →
    (∀ w < n, w%2=0 → Z w E=0 ∨
      (v ≤ w ∧ w%8=6 ∧ (4*z w=y+(L+2) ∨ 4*z w+2=y+2*(L+2)))) →
    (∀ w < n, w%2=0 → Z w E≠2) →
    (∀ w < n, w%2=0 → Z w (E-2)≠0 →
      ∃ j ≤ E-2, Z w j=2) →
    (∃ j ≤ E-2, j≠u+2 ∧ M ≤ 8*2^(E-2-j) ∧
      4*rumorSeq 2 (n+j) 2 (E-2-j)=M) →
    ∀ b < n, b%2=0 → b%8≠6 → Z b E=0 →
    (∀ s < E, Z b s≠0) →
    (∀ i < n, i%2=0 → Z i E≠0 →
      (∃ s < E, n+s+1 ≤ 2*Z b s ∧ n+s+1 ≤ 2*Z i s) ∧
      (∃ j < E, Z i j=2 ∧
        ∃ s < E, j ≤ s ∧ n+s+1 ≤ 2*Z b s ∧ 2*Z i s < n+s+1)) →
    4*Z b (E-2)=M → 2*Z b (E-1)=M →
    2*Z v (E-1) < M →
    (4*Z v (E-2) < M ∨
      (M < 2*Z v (E-2) ∧ 4*Z v (E-2) < 3*M)) →
    ∀ c, c+3 ≤ E → n+c+1 ≤ 2*Z b c → n+c+1 ≤ 2*Z v c →
    (∀ s < E, c < s → ¬ (n+s+1 ≤ 2*Z b s ∧ n+s+1 ≤ 2*Z v s)) →
    (u+2 ≤ c → (∃ r < c, u+2 ≤ r ∧ n+r+1 ≤ 2*Z b r ∧ 2*Z v r < n+r+1 ∧
      (∀ s < r, u+2 ≤ s → 2*Z b s < n+s+1 ∧ 2*Z v s < n+s+1))) →
    (∀ t, c < t → t < E →
      Z v t + Z b t < n+t+2 ∧
      ∀ p < n, p%2=0 → Z p t + Z b t + Z v t=n+t+2 →
        v < p ∧ p%8=6 ∧ Z p E + Z v E=M+2) →
    ∀ r, E<r → r≤2*k+4 → Z v r=2 →
      ∃ t, rumorSeq 2 (n+r) 2 t=0

-- In the remaining case the whole final interval is free of triple hits.
-- The two missing fibres are stated as sums to avoid truncated subtraction.
def H2 : Prop :=
  ∀ a v u k E y : Nat, 10 ≤ a → a%2=0 → v < 4*a → v%8=6 →
    (v ≤ a ∨ (a%8=0 ∧ v ≤ 2*a) ∨ 3*a < v) →
    4 ≤ u → u%8=4 →
    (∀ i ≤ u, 2 < rumorSeq 2 (4*a) v i) →
    4*rumorSeq 2 (4*a) v u=4*a+u+4 →
    let n := 4*a
    let M := n+E
    let L := n+2*k
    let Z := rumorSeq 2 n
    let z := fun w => Z w (2*k)
    u+2 < E → E ≤ 2*k → E%8=0 → L%8=0 →
    M%32≠16 → (∀ d ≤ E, 2 ≤ d → d%2=0 → ¬ 2^(d+1) ∣ M-d) →
    (∀ d ≤ L, ∀ q ≤ L, d%8=0 → L≠d+16*2^d+32*2^d*q) →
    (∃ r < n, r%2=0 ∧ Z r E=0 ∧
      4*Z r (E-2)=M) →
    y < L+2 → y%8=6 → z v≠0 →
    (∃ w < n, w%2=0 ∧ z w≠0 ∧ z w≠z v) →
    (∀ w < n, w%2=0 → Z w E=0 ∨
      (v ≤ w ∧ w%8=6 ∧ (4*z w=y+(L+2) ∨ 4*z w+2=y+2*(L+2)))) →
    (∀ w < n, w%2=0 → Z w E≠2) →
    (∀ w < n, w%2=0 → Z w (E-2)≠0 →
      ∃ j ≤ E-2, Z w j=2) →
    (∃ j ≤ E-2, j≠u+2 ∧ M ≤ 8*2^(E-2-j) ∧
      4*rumorSeq 2 (n+j) 2 (E-2-j)=M) →
    ∀ b < n, b%2=0 → b%8≠6 → Z b E=0 →
    (∀ s < E, Z b s≠0) →
    (∀ i < n, i%2=0 → Z i E≠0 →
      (∃ s < E, n+s+1 ≤ 2*Z b s ∧ n+s+1 ≤ 2*Z i s) ∧
      (∃ j < E, Z i j=2 ∧
        ∃ s < E, j ≤ s ∧ n+s+1 ≤ 2*Z b s ∧ 2*Z i s < n+s+1)) →
    4*Z b (E-2)=M → 2*Z b (E-1)=M →
    2*Z v (E-1) < M →
    (4*Z v (E-2) < M ∨
      (M < 2*Z v (E-2) ∧ 4*Z v (E-2) < 3*M)) →
    ∀ c, c+3 ≤ E → n+c+1 ≤ 2*Z b c → n+c+1 ≤ 2*Z v c →
    (∀ s < E, c < s → ¬ (n+s+1 ≤ 2*Z b s ∧ n+s+1 ≤ 2*Z v s)) →
    (u+2 ≤ c → (∃ r < c, u+2 ≤ r ∧ n+r+1 ≤ 2*Z b r ∧ 2*Z v r < n+r+1 ∧
      (∀ s < r, u+2 ≤ s → 2*Z b s < n+s+1 ∧ 2*Z v s < n+s+1))) →
    (∀ t, c < t → t < E →
      Z v t + Z b t < n+t+2 ∧
      ∀ p < n, p%2=0 → Z p t + Z b t + Z v t=n+t+2 →
        v < p ∧ p%8=6 ∧ Z p E + Z v E=M+2) →
    (∀ r, E<r → r≤2*k+4 → Z v r≠2) →
    (∀ p<n, p%2=0 →
      Z p (E-2)+Z v (E-2)≠3*Z b (E-2) ∧
      Z p (E-2)+Z v (E-2)≠M) →
    (∀ t, c<t → t<E → ∀ p<n, p%2=0 →
      Z p t+Z b t+Z v t≠n+t+2) →
    ∃ t, rumorSeq 2 (L+2) y t=0

variable {n v p E T y : Nat}

private theorem shift (n p d i : Nat) :
    rumorSeq 2 (n+d) (rumorSeq 2 n p d) i = rumorSeq 2 n p (d+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change 2*rumorSeq 2 (n+d) (rumorSeq 2 n p d) i % (i+1+(n+d)) =
      2*rumorSeq 2 n p (d+i) % (d+i+1+n)
    rw [ih,show i+1+(n+d)=d+i+1+n by omega]

private theorem restart {n v r x : Nat} (hit : rumorSeq 2 n v r = x) :
    (∃ t, rumorSeq 2 (n+r) x t = 0) ↔ ∃ t, rumorSeq 2 n v t = 0 := by
  subst x
  constructor
  · rintro ⟨t,e⟩
    exact ⟨r+t,(shift n v r t).symm.trans e⟩
  · rintro ⟨t,e⟩
    exact ⟨t,(shift n v r t).trans (keep_zero e (by omega))⟩

private theorem initial_hit {n v u : Nat} (size : 40 ≤ n) (hv : v < n)
    (eq : 4*rumorSeq 2 n v u = n+u+4) : rumorSeq 2 n v (u+2) = 2 := by
  rw [next_value hv,next_value hv]
  split_ifs <;> omega

private theorem evenRow {n w d : Nat} (ew : w%2 = 0) (en : n%2 = 0)
    (ed : d%2 = 0) : rumorSeq 2 n w d % 2 = 0 := by
  cases d with
  | zero => exact ew
  | succ i =>
    have dv : 2 ∣ i+1+n := by omega
    let q := 2 * rumorSeq 2 n w i / (i+1+n)
    have s : rumorSeq 2 n w (i+1) + q*(i+1+n) = 2*rumorSeq 2 n w i := by
      rw [Nat.mul_comm q]; exact Nat.mod_add_div _ _
    obtain ⟨z,hz⟩ := Nat.dvd_mul_left_of_dvd dv q
    omega

private theorem merge_arm (_hn : 40 ≤ n) (hp : p < n) (hy : y < n+T)
    (arm : 4*rumorSeq 2 n p T = y+(n+T+2) ∨ 4*rumorSeq 2 n p T+2 = y+2*(n+T+2)) :
    rumorSeq 2 n p (T+2) = y := by
  rw [next_value hp,next_value hp]
  rcases arm with arm | arm <;> split_ifs <;> omega

private theorem forced (hv : v < n)
    (hp : p < n) (le : E ≤ T)
    (sum : rumorSeq 2 n p E + rumorSeq 2 n v E = n+E+2)
    (meet : rumorSeq 2 n p (T+2) = rumorSeq 2 n v (T+2))
    (pos : rumorSeq 2 n v (T+2) ≠ 0)
    (none : ∀ s, E < s → s ≤ T+4 → rumorSeq 2 n v s ≠ 2) : False := by
  have bound (s : Nat) (es : E < s) (st : s ≤ T+2) : 2 < rumorSeq 2 n v s := by
    have nz : rumorSeq 2 n v s ≠ 0 := fun a => pos (keep_zero a st)
    have ne := none s es (by omega)
    have nx := none (s+1) (by omega) (by omega)
    rw [next_value hv] at nx
    split at nx <;> omega
  have path : ∀ s, E ≤ s → s ≤ T+2 → rumorSeq 2 n p s + rumorSeq 2 n v s = n+s+2 := by
    intro s es
    induction s,es using Nat.le_induction with
    | base => exact fun _ => sum
    | succ s es ih =>
      intro st
      have prev := ih (by omega)
      have a := bound (s+1) (by omega) st
      rw [next_value hv] at a
      rw [next_value hp,next_value hv]
      split_ifs at a ⊢ <;> omega
  have mid := path (T+2) (by omega) le_rfl
  apply none (T+4) (by omega) le_rfl
  rw [next_value hv,next_value hv]
  split_ifs <;> omega

-- Both possible preimages of a reflection, calculated with the last two moduli.
private theorem reflected {b : Nat} (size : 40 ≤ n) (early : 8 ≤ E)
    (hv : v < n) (hp : p < n) (q : 4*rumorSeq 2 n b (E-2) = n+E)
    (low : 2*rumorSeq 2 n v (E-1) < n+E)
    (high : 2 < rumorSeq 2 n v E)
    (hit : rumorSeq 2 n p (E-2)+rumorSeq 2 n v (E-2) = 3*rumorSeq 2 n b (E-2) ∨
      rumorSeq 2 n p (E-2)+rumorSeq 2 n v (E-2) = n+E) :
    rumorSeq 2 n p E + rumorSeq 2 n v E = n+E+2 := by
  have fix1 (a : Nat) (ha : a < n) : rumorSeq 2 n a (E-1) =
      if 2*rumorSeq 2 n a (E-2) < n+E-1 then 2*rumorSeq 2 n a (E-2) else 2*rumorSeq 2 n a (E-2)-(n+E-1) := by
    have e := next_value ha (E-2)
    rw [show E-2+1+n = n+E-1 by omega,show E-2+1 = E-1 by omega] at e
    exact e
  have fix2 (a : Nat) (ha : a < n) : rumorSeq 2 n a E =
      if 2*rumorSeq 2 n a (E-1) < n+E then 2*rumorSeq 2 n a (E-1) else 2*rumorSeq 2 n a (E-1)-(n+E) := by
    have e := next_value ha (E-1)
    rw [show E-1+1+n = n+E by omega,show E-1+1 = E by omega] at e
    exact e
  rw [fix1 v hv] at low
  rw [fix2 v hv,fix1 v hv] at high
  rw [fix2 p hp,fix2 v hv,fix1 p hp,fix1 v hv]
  split_ifs at low high ⊢ <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro back miss a v u k E y ha ea hv ev band hu eu pre eq n M L Z z before le ee el res holes gap
    death hy ey nv pair cover none sweep launch b hb eb bad d last mix q half fin band' c lim bc vc no order tail
  have size : 40 ≤ n := by unfold n; omega
  have first := initial_hit (n := n) size hv eq
  have ve : v%2 = 0 := by omega
  have live : rumorSeq 2 n v E ≠ 0 := fun e => nv (keep_zero e le)
  have short : y < n+2*k := by unfold L at hy el; omega
  have meet := merge_arm (n := n) (T := 2*k) size hv short
    (((cover v hv ve).resolve_left live).2.2)
  apply (restart first).mpr
  by_cases ret : ∃ r, E < r ∧ r ≤ 2*k+4 ∧ Z v r = 2
  · obtain ⟨r,lo,hi,e⟩ := ret
    exact (restart (n := n) (v := v) (r := r) e).mp (back a v u k E y ha ea hv ev band hu eu pre eq before le ee el res holes gap
      death hy ey nv pair cover none sweep launch b hb eb bad d last mix q half fin band' c lim bc vc no order tail r lo hi e)
  have nr : ∀ r, E < r → r ≤ 2*k+4 → Z v r ≠ 2 :=
    fun r lo hi e => ret ⟨r,lo,hi,e⟩
  have away (p : Nat) (hp : p < n) (ep : p%2 = 0) :
      rumorSeq 2 n p E + rumorSeq 2 n v E ≠ n+E+2 := by
    intro sum
    have lt := strict (n := n) hv E
    have other := merge_arm (n := n) (T := 2*k) size hp short
      (((cover p hp ep).resolve_left (by change rumorSeq 2 n p E ≠ 0; omega)).2.2)
    exact forced hv hp le sum (other.trans meet.symm) (by rw [meet]; omega) nr
  have parity := evenRow (n := n) (d := E) ve (by unfold n; omega) (by omega)
  have free : rumorSeq 2 n v E ≠ 2 := none v hv ve
  have high : 2 < rumorSeq 2 n v E := by omega
  apply (restart meet).mp
  rw [show n+(2*k+2)=L+2 by unfold L; omega]
  refine miss a v u k E y ha ea hv ev band hu eu pre eq before le ee el res holes gap
    death hy ey nv pair cover none sweep launch b hb eb bad d last mix q half fin band' c lim bc vc no order tail nr ?_ ?_
  · intro p hp ep
    have deny := mt (reflected (n := n) (b := b) size (by omega : 8 ≤ E) hv hp q fin high)
      (away p hp ep)
    exact ⟨fun e => deny (.inl e),fun e => deny (.inr e)⟩
  · intro t ct te p hp ep e
    exact away p hp ep ((tail t ct te).2 p hp ep e).2.2

end OMA.R_oeis_a177356_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
