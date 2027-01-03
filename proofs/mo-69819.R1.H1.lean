import OMAReductions.R_mo_69819_R1
import Mathlib

/-!
# The four-torus has a middle level with a fundamental class of finite norm

Target: `mo-69819.R1.H1`, a step of the reduction `reductions/mo-69819.R1.lean`.
Question: https://mathoverflow.net/questions/69819

The torus `T = R^4/Z^4` carries a smooth structure with an integral fundamental cycle and a self-indexing Morse function `f`.
The regular part of the level `f = 2` is an open 3-manifold `Y`. It has a locally finite integral fundamental cycle that is
homologous, through locally finite chains, to a real chain of finite norm.

**The tools are standard.** Simplicial approximation and fundamental classes are in A. Hatcher, *Algebraic Topology*, sections 2.C and
3.3. That amenable ends allow finite norm goes back to M. Gromov, *Volume and bounded cohomology* (1982). Only the existence of some
finite-norm representative is shown here. No positive lower bound is proved, so this step does not settle the question.

Take `f = sum sin^2(pi x_i)`. With `a = -cos(2 pi x)` and a suitable `b` of the sign of `sin(2 pi x)`, a circle becomes the square
`|a| + |b| = 1`. Then `T` is a product of four squares, and `Y` is the set where `sum a_i = 0` and some `b_i` is not zero.
The part `sum |a_i| <= 2` of `Y` is a union of 16 cuboctahedra. The rest consists of 6 cones over tori with the apex removed.

1. Parts Tup, Sng, Sml: chains of vertex tuples, barycentric subdivision, small simplices. Parts Ord, Prs: sorting of tuples and prisms.
2. Parts Cpx to Ndg: simplicial approximation relative to the ends, for a space covered by finitely many convex cells. Relative cycles of
   top degree are multiples of the signed sum of the top simplices, which is not a relative boundary.
3. Parts Lfc, Esc, Fnm: locally finite chains. A cycle in a cone without its apex bounds: push it to the missing point.
4. Parts Cov, Csp: in a torus end, doubling both circle coordinates multiplies the torus class by four. Filling in this way with weights
   `4^(-k)` gives a locally finite chain of finite norm.
5. Parts Tab to Yfn: the 320 tetrahedra of the core of `Y`, their boundary tori, and the theorem for `Y`.
6. Parts Tos, Tcx: the staircase triangulation of the product of four squares.
7. Parts Mor1, Mor2, Trn, Mor3: the smooth structure, the Morse function, the homeomorphisms, and the conclusion.
-/

/-! ### Part: Tup -/
section
namespace Tor
open Finset
noncomputable section

abbrev T (α : Type) (n : ℕ) := (Fin n → α) →₀ ℝ
variable {α β γ : Type}

def d (n : ℕ) : T α (n+1) →ₗ[ℝ] T α n :=
  Finsupp.linearCombination ℝ fun v => ∑ i : Fin (n+1), Finsupp.single (v ∘ i.succAbove) ((-1 : ℝ)^i.val)

def cone {n : ℕ} (a : α) : T α n →ₗ[ℝ] T α (n+1) :=
  Finsupp.lmapDomain ℝ ℝ (fun v => (Fin.cons a v : Fin (n+1) → α))

def mp {n : ℕ} (f : α → β) : T α n →ₗ[ℝ] T β n := Finsupp.lmapDomain ℝ ℝ (fun v => f ∘ v)

def e (v : Fin n → α) : T α n := Finsupp.single v 1

lemma d_e (v : Fin (n+1) → α) : d n (e v) = ∑ i : Fin (n+1), ((-1 : ℝ)^i.val) • e (v ∘ i.succAbove) := by
  simp [d, e]

lemma cone_e (a : α) (v : Fin n → α) : cone a (e v) = e (Fin.cons a v : Fin (n+1) → α) := by
  simp [cone, e, Finsupp.lmapDomain_apply]

lemma mp_e (f : α → β) (v : Fin n → α) : mp f (e v) = e (f ∘ v) := by
  simp [mp, e, Finsupp.lmapDomain_apply]

lemma ext_e {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : T α n →ₗ[ℝ] M} (h : ∀ v, f (e v) = g (e v)) : f = g := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  exact h v

/-- define a linear map on tuples -/
def lft {M : Type*} [AddCommGroup M] [Module ℝ M] (f : (Fin n → α) → M) : T α n →ₗ[ℝ] M := Finsupp.linearCombination ℝ f

@[simp] lemma lft_e {M : Type*} [AddCommGroup M] [Module ℝ M] (f : (Fin n → α) → M) (v : Fin n → α) : lft f (e v) = f v := by
  simp [lft, e]

lemma cons_face (a : α) (v : Fin (n+1) → α) (i : Fin (n+1)) :
    (Fin.cons a v : Fin (n+2) → α) ∘ i.succ.succAbove = Fin.cons a (v ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

lemma d_cone (a : α) (c : T α (n+1)) : d (n+1) (cone a c) = c - cone a (d n c) := by
  have : (d (n+1)).comp (cone a) = LinearMap.id - (cone a).comp (d (α := α) n) := by
    apply ext_e
    intro v
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, cone_e, d_e, map_sum, map_smul]
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_smul]
      congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [cons_face, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  exact congrArg (fun f => f c) this

lemma d_cone0 (a : α) (c : T α 0) : d 0 (cone a c) = c := by
  have : (d 0).comp (cone a) = (LinearMap.id : T α 0 →ₗ[ℝ] T α 0) := by
    apply ext_e
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, cone_e, d_e]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, univ_eq_empty, sum_empty, add_zero]
    congr 1
  exact congrArg (fun f => f c) this

lemma cons_eta (v : Fin (n+1) → α) : e v = cone (v 0) (e (Fin.tail v)) := by
  rw [cone_e, Fin.cons_self_tail]

lemma d_d : ∀ (n : ℕ) (c : T α (n+2)), d n (d (n+1) c) = 0 := by
  intro n
  induction n with
  | zero =>
    intro c
    have : (d 0).comp (d 1) = (0 : T α 2 →ₗ[ℝ] T α 0) := by
      apply ext_e
      intro v
      rw [LinearMap.comp_apply, cons_eta, d_cone, map_sub, d_cone0, sub_self, LinearMap.zero_apply]
    exact congrArg (fun f => f c) this
  | succ n ih =>
    intro c
    have : (d (n+1)).comp (d (n+2)) = (0 : T α (n+3) →ₗ[ℝ] T α (n+1)) := by
      apply ext_e
      intro v
      rw [LinearMap.comp_apply, cons_eta, d_cone, map_sub, d_cone, ih, map_zero, sub_zero, sub_self, LinearMap.zero_apply]
    exact congrArg (fun f => f c) this

lemma mp_d (f : α → β) (c : T α (n+1)) : mp f (d n c) = d n (mp f c) := by
  have : (mp f).comp (d n) = (d n).comp (mp (n := n+1) f) := by
    apply ext_e
    intro v
    simp only [LinearMap.comp_apply, d_e, map_sum, map_smul, mp_e]
    rfl
  exact congrArg (fun f => f c) this

lemma mp_cone (f : α → β) (a : α) (c : T α n) : mp f (cone a c) = cone (f a) (mp f c) := by
  have : (mp f).comp (cone a) = (cone (f a)).comp (mp (n := n) f) := by
    apply ext_e
    intro v
    simp only [LinearMap.comp_apply, cone_e, mp_e]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  exact congrArg (fun f => f c) this

lemma mp_mp (f : α → β) (g : β → γ) (c : T α n) : mp g (mp f c) = mp (g ∘ f) c := by
  have : (mp g).comp (mp f) = (mp (n := n) (g ∘ f)) := by
    apply ext_e
    intro v
    simp only [LinearMap.comp_apply, mp_e]
    rfl
  exact congrArg (fun f => f c) this

/-- subdivision with respect to a choice of centres -/
def sd (b : ∀ n, (Fin (n+1) → α) → α) : ∀ n, T α n →ₗ[ℝ] T α n
  | 0 => LinearMap.id
  | n+1 => lft fun v => cone (b n v) (sd b n (d n (e v)))

def th (b : ∀ n, (Fin (n+1) → α) → α) : ∀ n, T α n →ₗ[ℝ] T α (n+1)
  | 0 => 0
  | n+1 => lft fun v => cone (b n v) (e v - sd b (n+1) (e v) - th b n (d n (e v)))

variable (b : ∀ n, (Fin (n+1) → α) → α)

lemma sd_e (v : Fin (n+1) → α) : sd b (n+1) (e v) = cone (b n v) (sd b n (d n (e v))) := by simp [sd]
lemma th_e (v : Fin (n+1) → α) :
    th b (n+1) (e v) = cone (b n v) (e v - sd b (n+1) (e v) - th b n (d n (e v))) := by simp [th]

lemma d_sd : ∀ (n : ℕ) (c : T α (n+1)), d n (sd b (n+1) c) = sd b n (d n c) := by
  intro n
  induction n with
  | zero =>
    intro c
    have : (d 0).comp (sd b 1) = (sd b 0).comp (d 0) := by
      apply ext_e
      intro v
      rw [LinearMap.comp_apply, sd_e, d_cone0]; rfl
    exact congrArg (fun f => f c) this
  | succ n ih =>
    intro c
    have : (d (n+1)).comp (sd b (n+2)) = (sd b (n+1)).comp (d (n+1)) := by
      apply ext_e
      intro v
      rw [LinearMap.comp_apply, sd_e, d_cone, ih, d_d, map_zero, map_zero, sub_zero]; rfl
    exact congrArg (fun f => f c) this

lemma d_th : ∀ (n : ℕ) (c : T α (n+1)), d (n+1) (th b (n+1) c) + th b n (d n c) = c - sd b (n+1) c := by
  intro n
  have key : ∀ (v : Fin (n+1) → α), d n (e v - sd b (n+1) (e v) - th b n (d n (e v))) = 0 →
      d (n+1) (th b (n+1) (e v)) + th b n (d n (e v)) = e v - sd b (n+1) (e v) := by
    intro v h
    rw [th_e, d_cone, h, map_zero, sub_zero, sub_add_cancel]
  have fin : (∀ v : Fin (n+1) → α, d n (e v - sd b (n+1) (e v) - th b n (d n (e v))) = 0) →
      ∀ (c : T α (n+1)), d (n+1) (th b (n+1) c) + th b n (d n c) = c - sd b (n+1) c := by
    intro h c
    have : (d (n+1)).comp (th b (n+1)) + (th b n).comp (d n) = LinearMap.id - sd b (n+1) := by
      apply ext_e
      intro v
      exact key v (h v)
    exact congrArg (fun f => f c) this
  induction n with
  | zero =>
    apply fin
    intro v
    rw [map_sub, map_sub, d_sd]
    simp [sd, th]
  | succ n ih =>
    apply fin
    intro v
    rw [map_sub, map_sub, d_sd]
    have h := ih (fun v hv => by rw [th_e, d_cone, hv, map_zero, sub_zero, sub_add_cancel]) (by
      intro h c
      have : (d (n+1)).comp (th b (n+1)) + (th b n).comp (d n) = LinearMap.id - sd b (n+1) := by
        apply ext_e
        intro v
        change d (n+1) (th b (n+1) (e v)) + th b n (d n (e v)) = e v - sd b (n+1) (e v)
        rw [th_e, d_cone, h, map_zero, sub_zero, sub_add_cancel]
      exact congrArg (fun f => f c) this) (d (n+1) (e v))
    rw [d_d, map_zero, add_zero] at h
    rw [h, sub_self]

lemma mp_sd (b' : ∀ n, (Fin (n+1) → β) → β) (f : α → β) (hf : ∀ n v, f (b n v) = b' n (f ∘ v)) :
    ∀ (n : ℕ) (c : T α n), mp f (sd b n c) = sd b' n (mp f c) := by
  intro n
  induction n with
  | zero => intro c; rfl
  | succ n ih =>
    intro c
    have : (mp f).comp (sd b (n+1)) = (sd b' (n+1)).comp (mp f) := by
      apply ext_e
      intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mp_e, sd_e, sd_e, mp_cone, ih, mp_d, mp_e, hf]
    exact congrArg (fun f => f c) this

lemma mp_th (b' : ∀ n, (Fin (n+1) → β) → β) (f : α → β) (hf : ∀ n v, f (b n v) = b' n (f ∘ v)) :
    ∀ (n : ℕ) (c : T α n), mp f (th b n c) = th b' n (mp f c) := by
  intro n
  induction n with
  | zero => intro c; exact map_zero _
  | succ n ih =>
    intro c
    have : (mp f).comp (th b (n+1)) = (th b' (n+1)).comp (mp f) := by
      apply ext_e
      intro v
      have h : mp f (e v - sd b (n+1) (e v) - th b n (d n (e v))) =
          e (f ∘ v) - sd b' (n+1) (e (f ∘ v)) - th b' n (d n (e (f ∘ v))) := by
        rw [map_sub, map_sub, mp_sd b b' f hf, ih, mp_d, mp_e]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mp_e, th_e, th_e, mp_cone, h, hf]
    exact congrArg (fun f => f c) this

/-- prism between two vertex maps -/
def pr (f g : α → β) : ∀ n, T α n →ₗ[ℝ] T β (n+1)
  | 0 => 0
  | n+1 => lft fun v => e (Fin.cons (f (v 0)) (g ∘ v) : Fin (n+2) → β) - cone (f (v 0)) (pr f g n (e (Fin.tail v)))

lemma pr_cone (f g : α → β) (a : α) (c : T α n) :
    pr f g (n+1) (cone a c) = cone (f a) (mp g (cone a c)) - cone (f a) (pr f g n c) := by
  have : (pr f g (n+1)).comp (cone a) =
      (cone (f a)).comp ((mp g).comp (cone a)) - (cone (f a)).comp (pr f g n) := by
    apply ext_e
    intro v
    simp [pr, cone_e, mp_e]
  exact congrArg (fun f => f c) this

lemma d_pr (f g : α → β) : ∀ (n : ℕ) (c : T α (n+1)),
    d (n+1) (pr f g (n+1) c) + pr f g n (d n c) = mp g c - mp f c := by
  have red : ∀ n, (∀ (a : α) (v : Fin n → α), d (n+1) (pr f g (n+1) (cone a (e v))) + pr f g n (d n (cone a (e v)))
      = mp g (cone a (e v)) - mp f (cone a (e v))) → ∀ (c : T α (n+1)),
    d (n+1) (pr f g (n+1) c) + pr f g n (d n c) = mp g c - mp f c := by
    intro n h c
    have : (d (n+1)).comp (pr f g (n+1)) + (pr f g n).comp (d n) = mp g - mp f := by
      apply ext_e
      intro v
      rw [cons_eta]
      exact h _ _
    exact congrArg (fun f => f c) this
  intro n
  induction n with
  | zero =>
    apply red
    intro a v
    rw [pr_cone, map_sub, d_cone, d_cone, mp_cone, d_cone0, mp_cone, mp_e, mp_e]
    have h0 : pr f g 0 = 0 := rfl
    have h1 : g ∘ v = f ∘ v := by funext i; exact i.elim0
    simp only [h0, LinearMap.zero_apply, map_zero, h1]
    abel
  | succ n ih =>
    apply red
    intro a v
    have h := ih (e v)
    rw [pr_cone, map_sub, d_cone, d_cone, ← mp_d, d_cone, map_sub (mp g), map_sub (cone (f a)), map_sub (pr f g (n+1)), pr_cone]
    have h' : cone (f a) (d (n+1) (pr f g (n+1) (e v))) + cone (f a) (pr f g n (d n (e v)))
      = cone (f a) (mp g (e v)) - mp f (cone a (e v)) := by rw [← map_add, h, map_sub, mp_cone f]
    rw [← sub_eq_zero] at h' ⊢
    rw [← h']
    abel

/-- tuples with all entries in a set -/
def All (S : Set α) (n : ℕ) : Submodule ℝ (T α n) := Finsupp.supported ℝ ℝ {v | ∀ i, v i ∈ S}

lemma e_mem {S : Set α} {v : Fin n → α} (h : ∀ i, v i ∈ S) : e v ∈ All S n := Finsupp.single_mem_supported ℝ _ h

lemma All_le {S : Set α} {M : Type*} [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M) (f : T α n →ₗ[ℝ] M)
    (h : ∀ v : Fin n → α, (∀ i, v i ∈ S) → f (e v) ∈ N) {c : T α n} (hc : c ∈ All S n) : f c ∈ N := by
  have : All S n ≤ N.comap f := by
    unfold All
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  exact this hc

lemma cone_All {S : Set α} {a : α} (ha : a ∈ S) {c : T α n} (hc : c ∈ All S n) : cone a c ∈ All S (n+1) := by
  refine All_le _ _ (fun v hv => ?_) hc
  rw [cone_e]
  exact e_mem fun i => Fin.cases ha hv i

lemma mp_All {S : Set α} {S' : Set β} {f : α → β} (hf : ∀ x ∈ S, f x ∈ S') {c : T α n} (hc : c ∈ All S n) :
    mp f c ∈ All S' n := by
  refine All_le _ _ (fun v hv => ?_) hc
  rw [mp_e]
  exact e_mem fun i => hf _ (hv i)

lemma d_All {S : Set α} {c : T α (n+1)} (hc : c ∈ All S (n+1)) : d n c ∈ All S n := by
  refine All_le _ _ (fun v hv => ?_) hc
  rw [d_e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (e_mem fun j => hv _)

lemma pr_All {S : Set α} {S' : Set β} {f g : α → β} (hf : ∀ x ∈ S, f x ∈ S') (hg : ∀ x ∈ S, g x ∈ S') :
    ∀ (n : ℕ) {c : T α n}, c ∈ All S n → pr f g n c ∈ All S' (n+1) := by
  intro n
  induction n with
  | zero => intro c _; exact Submodule.zero_mem _
  | succ n ih =>
    intro c hc
    refine All_le _ _ (fun v hv => ?_) hc
    rw [pr, lft_e]
    refine Submodule.sub_mem _ (e_mem fun i => Fin.cases (hf _ (hv 0)) (fun i => hg _ (hv i)) i) (cone_All (hf _ (hv 0)) (ih ?_))
    exact e_mem fun i => hv _

end
end Tor
end

/-! ### Part: Sng -/
section
namespace Tor
open Finset OMA.S_mo_69819
noncomputable section

/-- finite real singular chains -/
abbrev Chains (X : Type) [TopologicalSpace X] (n : ℕ) := Simplex X n →₀ ℝ

def bd (X : Type) [TopologicalSpace X] (n : ℕ) : Chains X (n+1) →ₗ[ℝ] Chains X n :=
  Finsupp.linearCombination ℝ fun σ => ∑ i : Fin (n + 2), Finsupp.single (face σ i) ((-1 : ℝ) ^ i.val)

abbrev Dl (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def sg (σ : Simplex X n) : Chains X n := Finsupp.single σ 1

def lf {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Simplex X n → M) : Chains X n →ₗ[ℝ] M := Finsupp.linearCombination ℝ f

@[simp] lemma lf_sg {M : Type*} [AddCommGroup M] [Module ℝ M] (f : Simplex X n → M) (σ : Simplex X n) : lf f (sg σ) = f σ := by
  simp [lf, sg]

lemma ext_sg {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : Chains X n →ₗ[ℝ] M} (h : ∀ σ, f (sg σ) = g (sg σ)) : f = g := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  exact h v

def push (f : C(X,Y)) : Chains X n →ₗ[ℝ] Chains Y n := Finsupp.lmapDomain ℝ ℝ (fun σ => f.comp σ)

lemma push_sg (f : C(X,Y)) (σ : Simplex X n) : push f (sg σ) = sg (f.comp σ) := by
  simp [push, sg, Finsupp.lmapDomain_apply]


lemma bd_sg (σ : Simplex X (n+1)) : bd X n (sg σ) = ∑ i : Fin (n+2), ((-1 : ℝ)^i.val) • sg (face σ i) := by
  simp [bd, sg]

lemma push_bd (f : C(X,Y)) (c : Chains X (n+1)) : push f (bd X n c) = bd Y n (push f c) := by
  have : (push f).comp (bd X n) = (bd Y n).comp (push f) := by
    apply ext_sg
    intro σ
    simp only [LinearMap.comp_apply, bd_sg, map_sum, map_smul, push_sg]
    rfl
  exact congrArg (fun f => f c) this

lemma push_push (f : C(X,Y)) (g : C(Y,Z)) (c : Chains X n) : push g (push f c) = push (g.comp f) c := by
  have : (push g).comp (push f) = push (n := n) (g.comp f) := by
    apply ext_sg
    intro σ
    simp only [LinearMap.comp_apply, push_sg]
    rfl
  exact congrArg (fun f => f c) this

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {K : Set E} {K' : Set E'} (hK : Convex ℝ K) (hK' : Convex ℝ K')

/-- affine simplex with given vertices -/
def R (v : Fin (n+1) → K) : C(Dl n, K) :=
  ⟨fun x => ⟨∑ i, x.val i • (v i : E), hK.sum_mem (fun i _ => x.2.1 i) x.2.2 (fun i _ => (v i).2)⟩, by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

lemma R_val (v : Fin (n+1) → K) (x : Dl n) : (R hK v x : E) = ∑ i, x.val i • (v i : E) := rfl

lemma Dn (n : ℕ) : Convex ℝ (stdSimplex ℝ (Fin (n+1))) := convex_stdSimplex ℝ _

def Vt (n : ℕ) : Fin (n+1) → Dl n := fun i => stdSimplex.vertex i

lemma R_Vt (v : Fin (n+1) → K) (j : Fin (n+1)) : R hK v (Vt n j) = v j := by
  apply Subtype.ext
  rw [R_val, Finset.sum_eq_single j]
  · simp [Vt]
  · intro i _ h; simp [Vt, h]
  · simp

lemma R_id : R (Dn n) (Vt n) = ContinuousMap.id _ := by
  ext x : 1
  apply Subtype.ext
  rw [R_val]
  funext j
  simp [Vt, Pi.single_apply]

/-- maps compatible with affine simplices -/
def Af (f : K → K') : Prop := ∀ (n : ℕ) (v : Fin (n+1) → K) (x : Dl n), f (R hK v x) = R hK' (f ∘ v) x

lemma Af_R (v : Fin (m+1) → K) : Af (Dn m) hK (R hK v) := by
  intro n w x
  apply Subtype.ext
  rw [R_val, R_val]
  simp only [Function.comp_apply, R_val, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul]
  congr 1
  rw [Finset.sum_apply]
  rfl

/-- realization of tuple chains -/
def re : T K (n+1) →ₗ[ℝ] Chains K n := Finsupp.lmapDomain ℝ ℝ (fun v => R hK v)

lemma re_e (v : Fin (n+1) → K) : re hK (e v) = sg (R hK v) := by
  simp [re, sg, e, Finsupp.lmapDomain_apply]

lemma face_R (v : Fin (n+2) → K) (i : Fin (n+2)) : face (R hK v) i = R hK (v ∘ i.succAbove) := by
  ext x : 1
  apply Subtype.ext
  change ∑ j, (stdSimplex.map i.succAbove x).val j • (v j : E) = ∑ j, x.val j • (v (i.succAbove j) : E)
  have h : ∀ j, (stdSimplex.map i.succAbove x).val j = ∑ k with i.succAbove k = j, x.val k := fun j =>
    FunOnFinite.linearMap_apply_apply ..
  simp only [h, Finset.sum_smul]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := i.succAbove) (f := fun k => x.val k • (v (i.succAbove k) : E))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
  rw [(Finset.mem_filter.mp hk).2]

lemma re_d (c : T K (n+2)) : re hK (d (n+1) c) = bd K n (re hK c) := by
  have : (re hK).comp (d (n+1)) = (bd K n).comp (re hK) := by
    apply ext_e
    intro σ
    simp only [LinearMap.comp_apply, d_e, bd_sg, map_sum, map_smul, re_e, face_R]
  exact congrArg (fun f => f c) this

lemma push_re (f : C(K,K')) (hf : Af hK hK' f) (c : T K (n+1)) : push f (re hK c) = re hK' (mp f c) := by
  have : (push f).comp (re hK) = (re hK').comp (mp (n := n+1) f) := by
    apply ext_e
    intro σ
    simp only [LinearMap.comp_apply, re_e, push_sg, mp_e]
    congr 1
    ext x : 1
    exact hf _ _ _
  exact congrArg (fun f => f c) this

def bary (n : ℕ) (v : Fin (n+1) → K) : K := R hK v stdSimplex.barycenter

lemma bary_af (f : K → K') (hf : Af hK hK' f) (n : ℕ) (v : Fin (n+1) → K) : f (bary hK n v) = bary hK' n (f ∘ v) :=
  hf _ _ _

def Sd (X : Type) [TopologicalSpace X] (n : ℕ) : Chains X n →ₗ[ℝ] Chains X n :=
  lf fun σ => push σ (re (Dn n) (sd (bary (Dn n)) (n+1) (e (Vt n))))

def Th (X : Type) [TopologicalSpace X] (n : ℕ) : Chains X n →ₗ[ℝ] Chains X (n+1) :=
  lf fun σ => push σ (re (Dn n) (th (bary (Dn n)) (n+1) (e (Vt n))))

lemma Sd_push (f : C(X,Y)) (c : Chains X n) : push f (Sd X n c) = Sd Y n (push f c) := by
  have : (push f).comp (Sd X n) = (Sd Y n).comp (push f) := by
    apply ext_sg
    intro σ
    simp only [LinearMap.comp_apply, push_sg, Sd, lf_sg, push_push]
  exact congrArg (fun f => f c) this

lemma Th_push (f : C(X,Y)) (c : Chains X n) : push f (Th X n c) = Th Y n (push f c) := by
  have : (push f).comp (Th X n) = (Th Y n).comp (push f) := by
    apply ext_sg
    intro σ
    simp only [LinearMap.comp_apply, push_sg, Th, lf_sg, push_push]
  exact congrArg (fun f => f c) this

lemma mp_Vt (v : Fin (n+1) → K) : mp (R hK v) (e (Vt n)) = e v := by
  rw [mp_e]; congr 1; funext j; exact R_Vt hK v j

lemma Sd_re (c : T K (n+1)) : Sd K n (re hK c) = re hK (sd (bary hK) (n+1) c) := by
  have : (Sd K n).comp (re hK) = (re hK).comp (sd (bary hK) (n+1)) := by
    apply ext_e
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, re_e, Sd, lf_sg, push_re _ _ _ (Af_R hK v),
      mp_sd _ (bary hK) _ (bary_af _ _ _ (Af_R hK v)), mp_Vt]
  exact congrArg (fun f => f c) this

lemma Th_re (c : T K (n+1)) : Th K n (re hK c) = re hK (th (bary hK) (n+1) c) := by
  have : (Th K n).comp (re hK) = (re hK).comp (th (bary hK) (n+1)) := by
    apply ext_e
    intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, re_e, Th, lf_sg, push_re _ _ _ (Af_R hK v),
      mp_th _ (bary hK) _ (bary_af _ _ _ (Af_R hK v)), mp_Vt]
  exact congrArg (fun f => f c) this

lemma sg_eq (σ : Simplex X n) : sg σ = push σ (re (Dn n) (e (Vt n))) := by
  rw [re_e, R_id, push_sg]; rfl

lemma bd_Sd (c : Chains X (n+1)) : bd X n (Sd X (n+1) c) = Sd X n (bd X n c) := by
  have : (bd X n).comp (Sd X (n+1)) = (Sd X n).comp (bd X n) := by
    apply ext_sg
    intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sg_eq, ← push_bd, ← Sd_push, ← Sd_push, ← push_bd, Sd_re, ← re_d, ← re_d,
      d_sd, Sd_re]
  exact congrArg (fun f => f c) this

lemma bd_Th (c : Chains X (n+1)) :
    bd X (n+1) (Th X (n+1) c) + Th X n (bd X n c) = c - Sd X (n+1) c := by
  have : (bd X (n+1)).comp (Th X (n+1)) + (Th X n).comp (bd X n) = LinearMap.id - Sd X (n+1) := by
    apply ext_sg
    intro σ
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, sg_eq,
      ← push_bd, ← Sd_push, ← Th_push, ← Th_push, ← push_bd, Sd_re, Th_re, ← re_d, ← re_d, Th_re, ← map_add, ← map_add, d_th,
      map_sub, map_sub]
  exact congrArg (fun f => f c) this

lemma bd_bd (c : Chains X (n+2)) : bd X n (bd X (n+1) c) = 0 := by
  have : (bd X n).comp (bd X (n+1)) = 0 := by
    apply ext_sg
    intro σ
    rw [LinearMap.comp_apply, sg_eq, ← push_bd, ← push_bd, ← re_d, ← re_d, d_d, map_zero, map_zero, LinearMap.zero_apply]
  exact congrArg (fun f => f c) this

/-- chains of simplices inside a set -/
def In (S : Set X) (n : ℕ) : Submodule ℝ (Chains X n) := Finsupp.supported ℝ ℝ {σ | ∀ x, σ x ∈ S}

lemma sg_mem {S : Set X} {σ : Simplex X n} (h : ∀ x, σ x ∈ S) : sg σ ∈ In S n := Finsupp.single_mem_supported ℝ _ h

lemma In_le {S : Set X} {M : Type*} [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M) (f : Chains X n →ₗ[ℝ] M)
    (h : ∀ σ : Simplex X n, (∀ x, σ x ∈ S) → f (sg σ) ∈ N) {c : Chains X n} (hc : c ∈ In S n) : f c ∈ N := by
  have : In S n ≤ N.comap f := by
    unfold In
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  exact this hc

lemma In_mono {S S' : Set X} (h : S ⊆ S') {c : Chains X n} (hc : c ∈ In S n) : c ∈ In S' n :=
  fun σ hσ x => h (show σ x ∈ S from hc hσ x)

lemma push_In {S : Set X} {S' : Set Y} (f : C(X,Y)) (h : ∀ x ∈ S, f x ∈ S') {c : Chains X n} (hc : c ∈ In S n) :
    push f c ∈ In S' n := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [push_sg]
  exact sg_mem fun x => h _ (hσ x)

lemma top_In (c : Chains X n) : c ∈ In (Set.univ : Set X) n := fun _ _ _ => trivial

lemma bd_In {S : Set X} {c : Chains X (n+1)} (hc : c ∈ In S (n+1)) : bd X n c ∈ In S n := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [bd_sg]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (sg_mem fun x => hσ _)

lemma Sd_In {S : Set X} {c : Chains X n} (hc : c ∈ In S n) : Sd X n c ∈ In S n := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [Sd, lf_sg]
  exact push_In (S := Set.univ) σ (fun x _ => hσ x) (top_In _)

lemma Th_In {S : Set X} {c : Chains X n} (hc : c ∈ In S n) : Th X n c ∈ In S (n+1) := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [Th, lf_sg]
  exact push_In (S := Set.univ) σ (fun x _ => hσ x) (top_In _)

lemma re_In {S : Set E} (hS : Convex ℝ S) {c : T K (n+1)} (hc : c ∈ All ((↑) ⁻¹' S : Set K) (n+1)) :
    re hK c ∈ In ((↑) ⁻¹' S : Set K) n := by
  refine All_le _ _ (fun v hv => ?_) hc
  rw [re_e]
  exact sg_mem fun x => hS.sum_mem (fun i _ => x.2.1 i) x.2.2 (fun i _ => hv i)

end
end Tor
end

/-! ### Part: Sml -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
variable {X : Type} [TopologicalSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K)

/-- tuples in `S` with pairwise distances at most `r` -/
def Sm (S : Set E) (r : ℝ) (n : ℕ) : Submodule ℝ (T K n) :=
  Finsupp.supported ℝ ℝ {v | (∀ i, (v i : E) ∈ S) ∧ ∀ i j, dist (v i : E) (v j) ≤ r}

lemma Sm_e {S : Set E} {r : ℝ} {v : Fin n → K} (h : ∀ i, (v i : E) ∈ S) (h' : ∀ i j, dist (v i : E) (v j) ≤ r) :
    e v ∈ Sm S r n := Finsupp.single_mem_supported ℝ _ ⟨h, h'⟩

lemma Sm_le {S : Set E} {r : ℝ} {M : Type*} [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M) (f : T K n →ₗ[ℝ] M)
    (h : ∀ v : Fin n → K, (∀ i, (v i : E) ∈ S) → (∀ i j, dist (v i : E) (v j) ≤ r) → f (e v) ∈ N)
    {c : T K n} (hc : c ∈ Sm S r n) : f c ∈ N := by
  have : Sm S r n ≤ N.comap f := by
    unfold Sm
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv.1 hv.2
  exact this hc

lemma bary_dist {n : ℕ} (v : Fin (n+1) → K) {r : ℝ} (h : ∀ i j, dist (v i : E) (v j) ≤ r) (i : Fin (n+1)) :
    dist (v i : E) (bary hK n v) ≤ n / (n+1) * r := by
  have h1 : (bary hK n v : E) - v i = ∑ j, ((n:ℝ)+1)⁻¹ • ((v j : E) - v i) := by
    have hb : (bary hK n v : E) = ∑ j, ((n:ℝ)+1)⁻¹ • (v j : E) := by
      change ∑ j, (stdSimplex.barycenter : Dl n).val j • (v j : E) = _
      simp
    rw [hb]
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity), one_smul]
  rw [dist_comm, dist_eq_norm, h1]
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  calc _ ≤ ∑ j, ‖((n:ℝ)+1)⁻¹ • ((v j : E) - v i)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (if j = i then 0 else ((n:ℝ)+1)⁻¹ * r) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with hj
        · rw [hj, sub_self, smul_zero, norm_zero]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (h j i) (by positivity)
    _ = n / (n+1) * r := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), if_pos rfl, add_zero,
          Finset.sum_congr rfl (g := fun _ => ((n:ℝ)+1)⁻¹ * r) (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          Nat.add_sub_cancel, nsmul_eq_mul]
        ring

def rho (n : ℕ) : ℝ := (n - 1 : ℝ) / n

lemma bary_mem {S : Set E} (hS : Convex ℝ S) {n : ℕ} (v : Fin (n+1) → K) (h : ∀ i, (v i : E) ∈ S) :
    (bary hK n v : E) ∈ S :=
  hS.sum_mem (fun i _ => (stdSimplex.barycenter : Dl n).2.1 i) (stdSimplex.barycenter : Dl n).2.2 (fun i _ => h i)

lemma sd_Sm : ∀ (n : ℕ) {S : Set E} (_ : Convex ℝ S) {r : ℝ} (_ : 0 ≤ r) {c : T K n}, c ∈ Sm S r n →
    sd (bary hK) n c ∈ Sm S (rho n * r) n := by
  intro n
  induction n with
  | zero =>
    intro S hS r hr c hc
    refine Sm_le _ _ (fun v _ _ => ?_) hc
    exact Sm_e (fun i => i.elim0) (fun i => i.elim0)
  | succ n ih =>
    intro S hS r hr c hc
    refine Sm_le _ _ (fun v hv hr' => ?_) hc
    have hrho : rho (n+1) = n / (n+1) := by simp [rho]
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    rw [sd_e]
    set b := bary hK n v
    let S' := S ∩ Metric.closedBall (b : E) (rho (n+1) * r)
    have hS' : Convex ℝ S' := hS.inter (convex_closedBall _ _)
    have h1 : d n (e v) ∈ Sm (K := K) S' r n := by
      rw [d_e]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Sm_e (fun j => ⟨hv _, ?_⟩) (fun j k => hr' _ _))
      rw [Metric.mem_closedBall, hrho]
      exact bary_dist hK v hr' _
    refine Sm_le _ _ (fun w hw hw' => ?_) (ih hS' hr h1)
    rw [cone_e]
    have hpos : 0 ≤ rho (n+1) * r := by rw [hrho]; positivity
    have hle : rho n * r ≤ rho (n+1) * r := by
      apply mul_le_mul_of_nonneg_right _ hr
      rw [hrho, rho]
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have h0 : (0:ℝ) < n := by exact_mod_cast h
        rw [div_le_div_iff₀ h0 hn]; nlinarith
    refine Sm_e (fun i => ?_) (fun i j => ?_)
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact bary_mem hK hS v hv
      · exact (hw i).1
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hpos
      · simp only [Fin.cons_zero, Fin.cons_succ]; rw [dist_comm]; exact (hw j).2
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact (hw i).2
      · simp only [Fin.cons_succ]; exact (hw' i j).trans hle

lemma sd_pow_Sm {n m : ℕ} {S : Set E} (hS : Convex ℝ S) {r : ℝ} (hr : 0 ≤ r) {c : T K (n+1)} (hc : c ∈ Sm S r (n+1)) :
    ((sd (bary hK) (n+1))^m) c ∈ Sm S (rho (n+1)^m * r) (n+1) := by
  have h0 : 0 ≤ rho (n+1) := by simp only [rho, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
  induction m with
  | zero => simpa using hc
  | succ m ih =>
    rw [pow_succ' (sd _ _), Module.End.mul_apply, pow_succ' (rho _), mul_assoc]
    exact sd_Sm hK _ hS (mul_nonneg (pow_nonneg h0 _) hr) ih

lemma Sd_pow_sg (σ : Simplex X n) (m : ℕ) :
    ((Sd X n)^m) (sg σ) = push σ (re (Dn n) (((sd (bary (Dn n)) (n+1))^m) (e (Vt n)))) := by
  induction m with
  | zero => exact sg_eq σ
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, ← Sd_push, Sd_re, pow_succ', Module.End.mul_apply]

lemma small_sg (σ : Simplex X n) {ι : Type} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (h : ∀ x, ∃ i, σ x ∈ U i) :
    ∀ᶠ m in atTop, ((Sd X n)^m) (sg σ) ∈ ⨆ i, In (U i) n := by
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (s := (Set.univ : Set (Dl n))) isCompact_univ
    (c := fun i => σ ⁻¹' (U i)) (fun i => (hU i).preimage σ.continuous)
    (fun x _ => by obtain ⟨i, hi⟩ := h x; exact Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hr0 : 0 ≤ rho (n+1) := by simp only [rho, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]; positivity
  have hr1 : rho (n+1) < 1 := by
    simp only [rho, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [div_lt_one (by positivity)]; linarith
  let B : ℝ := Metric.diam (Set.univ : Set (Dl n))
  have hB : ∀ i j, dist (Vt n i : Fin (n+1) → ℝ) (Vt n j) ≤ B := fun i j =>
    Metric.dist_le_diam_of_mem (isCompact_univ.isBounded) (Set.mem_univ (Vt n i)) (Set.mem_univ (Vt n j))
  have ht : Tendsto (fun m => rho (n+1)^m * B) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm
  rw [Sd_pow_sg]
  have h1 := sd_pow_Sm (Dn n) (m := m) (S := Set.univ) convex_univ Metric.diam_nonneg (Sm_e (fun _ => trivial) hB)
  refine Sm_le (Submodule.comap (push σ) (⨆ i, In (U i) n)) (re (Dn n)) (fun v _ hv => ?_) h1
  obtain ⟨i, hi⟩ := hL (v 0) trivial
  apply Submodule.mem_iSup_of_mem i
  rw [re_e]
  refine push_In (S := Metric.ball (v 0) δ) σ (fun x hx => hi hx) (sg_mem fun x => ?_)
  have : (R (Dn n) v x : Fin (n+1) → ℝ) ∈ Metric.ball (v 0 : Fin (n+1) → ℝ) δ :=
    (convex_ball _ _).sum_mem (fun i _ => x.2.1 i) x.2.2 (fun i _ => (hv i 0).trans_lt hm)
  exact this

lemma small {S : Set X} {ι : Type} (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (h : ∀ x ∈ S, ∃ i, x ∈ U i)
    {c : Chains X n} (hc : c ∈ In S n) : ∀ᶠ m in atTop, ((Sd X n)^m) c ∈ ⨆ i, In (U i) n := by
  let N : Submodule ℝ (Chains X n) :=
    { carrier := {c | ∀ᶠ m in atTop, ((Sd X n)^m) c ∈ ⨆ i, In (U i) n}
      add_mem' := fun {a b} ha hb => by
        filter_upwards [ha, hb] with m h1 h2
        rw [map_add]; exact Submodule.add_mem _ h1 h2
      zero_mem' := Eventually.of_forall fun m => by rw [map_zero]; exact Submodule.zero_mem _
      smul_mem' := fun a b hb => by
        filter_upwards [hb] with m h1
        rw [map_smul]; exact Submodule.smul_mem _ _ h1 }
  exact In_le N LinearMap.id (fun σ hσ => small_sg σ U hU fun x => h _ (hσ x)) hc

lemma bd_Sd_pow (m : ℕ) (c : Chains X (n+1)) : bd X n (((Sd X (n+1))^m) c) = ((Sd X n)^m) (bd X n c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, bd_Sd, ih, pow_succ', Module.End.mul_apply]

lemma Sd_pow_In {S : Set X} {c : Chains X n} (hc : c ∈ In S n) (m : ℕ) : ((Sd X n)^m) c ∈ In S n := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact Sd_In ih

/-- subdividing a relative cycle does not change its class -/
lemma Sd_rel' {ι : Type} {S : ι → Set X} (m : ℕ) {c : Chains X (n+1)} (hc : bd X n c ∈ ⨆ i, In (S i) n) :
    ∃ b, ∃ f ∈ ⨆ i, In (S i) (n+1), c - ((Sd X (n+1))^m) c = bd X (n+1) b + f := by
  have hTh : ∀ c ∈ ⨆ i, In (S i) n, Th X n c ∈ ⨆ i, In (S i) (n+1) := fun c hc =>
    (iSup_le fun i c hc => Submodule.mem_iSup_of_mem i (Th_In hc) :
      ⨆ i, In (S i) n ≤ (⨆ i, In (S i) (n+1)).comap (Th X n)) hc
  have hSd : ∀ m, ∀ c ∈ ⨆ i, In (S i) n, ((Sd X n)^m) c ∈ ⨆ i, In (S i) n := fun m c hc =>
    (iSup_le fun i c hc => Submodule.mem_iSup_of_mem i (Sd_pow_In hc m) :
      ⨆ i, In (S i) n ≤ (⨆ i, In (S i) n).comap ((Sd X n)^m)) hc
  induction m with
  | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
  | succ m ih =>
    obtain ⟨b, f, hf, h⟩ := ih
    refine ⟨b + Th X (n+1) (((Sd X (n+1))^m) c), f + Th X n (bd X n (((Sd X (n+1))^m) c)),
      Submodule.add_mem _ hf (hTh _ (by rw [bd_Sd_pow]; exact hSd m _ hc)), ?_⟩
    have h2 := bd_Th (((Sd X (n+1))^m) c)
    rw [pow_succ', Module.End.mul_apply, map_add,
      show c - Sd X (n+1) (((Sd X (n+1))^m) c) = (c - ((Sd X (n+1))^m) c) + (((Sd X (n+1))^m) c - Sd X (n+1) (((Sd X (n+1))^m) c)) by abel,
      h, ← h2]
    abel

end
end Tor
end

/-! ### Part: Ord -/
section
namespace Tor
open Finset
noncomputable section

lemma All_mono {α : Type} {S S' : Set α} (h : S ⊆ S') {c : T α n} (hc : c ∈ All S n) : c ∈ All S' n :=
  fun w hw j => h (show w j ∈ S from hc hw j)

section htp
variable {α : Type} (f : ∀ n, T α n →ₗ[ℝ] T α n)

/-- cone homotopy between a chain map on tuples and the identity -/
def H : ∀ n, T α n →ₗ[ℝ] T α (n+1)
  | 0 => 0
  | n+1 => lft fun v => cone (v 0) (f (n+1) (e v) - e v - H n (d n (e v)))

lemma H_e (v : Fin (n+1) → α) : H f (n+1) (e v) = cone (v 0) (f (n+1) (e v) - e v - H f n (d n (e v))) := by simp [H]

lemma d_H (h0 : ∀ c, f 0 c = c) (hd : ∀ n c, d n (f (n+1) c) = f n (d n c)) :
    ∀ (n : ℕ) (c : T α (n+1)), d (n+1) (H f (n+1) c) + H f n (d n c) = f (n+1) c - c := by
  have fin : ∀ n, (∀ v : Fin (n+1) → α, d n (f (n+1) (e v) - e v - H f n (d n (e v))) = 0) →
      ∀ (c : T α (n+1)), d (n+1) (H f (n+1) c) + H f n (d n c) = f (n+1) c - c := by
    intro n h c
    have : (d (n+1)).comp (H f (n+1)) + (H f n).comp (d n) = f (n+1) - LinearMap.id := by
      apply ext_e
      intro v
      change d (n+1) (H f (n+1) (e v)) + H f n (d n (e v)) = f (n+1) (e v) - e v
      rw [H_e, d_cone, h v, map_zero, sub_zero, sub_add_cancel]
    exact congrArg (fun f => f c) this
  intro n
  induction n with
  | zero =>
    apply fin
    intro v
    rw [map_sub, map_sub, hd, h0]
    simp [H]
  | succ n ih =>
    apply fin
    intro v
    have h := ih (d (n+1) (e v))
    rw [d_d, map_zero, add_zero] at h
    rw [map_sub, map_sub, hd, h, sub_self]

lemma H_All (P : Set α → Prop) (hP : ∀ S S', S ⊆ S' → P S' → P S)
    (hf : ∀ n (v : Fin n → α), P (Set.range v) → f n (e v) ∈ All (Set.range v) n) :
    ∀ n (v : Fin n → α), P (Set.range v) → H f n (e v) ∈ All (Set.range v) (n+1) := by
  intro n
  induction n with
  | zero => intro v _; exact Submodule.zero_mem _
  | succ n ih =>
    intro v hv
    rw [H_e]
    refine cone_All (Set.mem_range_self 0) (Submodule.sub_mem _ (Submodule.sub_mem _ (hf _ v hv) (e_mem fun i => Set.mem_range_self i)) ?_)
    rw [d_e, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    have hs : Set.range (v ∘ i.succAbove) ⊆ Set.range v := Set.range_comp_subset_range _ _
    exact All_mono hs (ih _ (hP _ _ hs hv))
end htp

variable {α : Type} [LinearOrder α]

/-- signed insertion into a sorted tuple -/
def ins (v : α) : ∀ n, (Fin n → α) → T α (n+1)
  | 0, _ => e (fun _ => v)
  | n+1, t => if v < t 0 then e (Fin.cons v t : Fin (n+2) → α) else if v = t 0 then 0 else - cone (t 0) (ins v n (Fin.tail t))

def J (v : α) (n : ℕ) : T α n →ₗ[ℝ] T α (n+1) := lft (ins v n)

lemma J_lt (v : α) (t : Fin n → α) (h : ∀ i, v < t i) : J v n (e t) = cone v (e t) := by
  rw [J, lft_e, cone_e]
  cases n with
  | zero => rw [ins]; congr 1; funext i; rw [Fin.eq_zero i]; rfl
  | succ n => rw [ins, if_pos (h 0)]

lemma J_cone_eq (v : α) (c : T α n) : J v (n+1) (cone v c) = 0 := by
  have : (J v (n+1)).comp (cone v) = 0 := by
    apply ext_e; intro t
    rw [LinearMap.comp_apply, cone_e, J, lft_e, ins]; simp
  exact congrArg (fun f => f c) this

lemma J_cone_gt (v a : α) (h : a < v) (c : T α n) : J v (n+1) (cone a c) = - cone a (J v n c) := by
  have : (J v (n+1)).comp (cone a) = - (cone a).comp (J v n) := by
    apply ext_e; intro t
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.comp_apply, cone_e, J, J, lft_e, lft_e, ins]
    simp [not_lt.mpr h.le, h.ne']
  exact congrArg (fun f => f c) this

lemma d_J0 (v : α) (c : T α 0) : d 0 (J v 0 c) = c := by
  have : (d 0).comp (J v 0) = (LinearMap.id : T α 0 →ₗ[ℝ] _) := by
    apply ext_e; intro t
    rw [LinearMap.comp_apply, J_lt v t (fun i => i.elim0), d_cone0]; rfl
  exact congrArg (fun f => f c) this

lemma d_J_e (v : α) : ∀ (n : ℕ) (t : Fin (n+1) → α), StrictMono t → d (n+1) (J v (n+1) (e t)) + J v n (d n (e t)) = e t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have h0 : e t = cone (t 0) (e (Fin.tail t)) := cons_eta t
    rcases lt_trichotomy v (t 0) with h | h | h
    · rw [J_lt v t (fun i => by rw [Fin.eq_zero i]; exact h), d_cone, d_e, map_sum, map_sum, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_zero, add_zero]
      intro i _
      rw [map_smul, map_smul, J_lt v _ (fun i => i.elim0), sub_self]
    · rw [h0, ← h, J_cone_eq, map_zero, d_cone0, J_lt v _ (fun i => i.elim0)]; exact zero_add _
    · rw [h0, J_cone_gt _ _ h, d_cone0, map_neg, d_cone, d_J0]; abel
  | succ n ih =>
    intro t ht
    have h0 : e t = cone (t 0) (e (Fin.tail t)) := cons_eta t
    have htl : StrictMono (Fin.tail t) := fun i j hij => ht (Fin.succ_lt_succ_iff.mpr hij)
    rcases lt_trichotomy v (t 0) with h | h | h
    · have hv : ∀ i, v < t i := fun i => h.trans_le (ht.monotone (Fin.zero_le i))
      rw [J_lt v t hv, d_cone, d_e, map_sum, map_sum, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_zero, add_zero]
      intro i _
      rw [map_smul, map_smul, J_lt v (t ∘ i.succAbove) (fun j => hv _), sub_self]
    · rw [h0, ← h, J_cone_eq, map_zero, zero_add, d_cone, map_sub, J_cone_eq, sub_zero, J_lt]
      intro i; rw [h]; exact ht (Fin.succ_pos i)
    · rw [h0, J_cone_gt _ _ h, d_cone, map_neg, d_cone, map_sub, J_cone_gt _ _ h]
      have h1 := congrArg (cone (t 0)) (ih _ htl)
      rw [map_add] at h1
      rw [← h1]; abel

/-- strictly increasing tuples with entries in a set -/
def So (S : Set α) (n : ℕ) : Submodule ℝ (T α n) := Finsupp.supported ℝ ℝ {v | StrictMono v ∧ ∀ i, v i ∈ S}

lemma So_mem {S : Set α} {v : Fin n → α} (h : StrictMono v) (h' : ∀ i, v i ∈ S) : e v ∈ So S n :=
  Finsupp.single_mem_supported ℝ _ ⟨h, h'⟩

lemma So_le {S : Set α} {M : Type*} [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M) (f : T α n →ₗ[ℝ] M)
    (h : ∀ v : Fin n → α, StrictMono v → (∀ i, v i ∈ S) → f (e v) ∈ N) {c : T α n} (hc : c ∈ So S n) : f c ∈ N := by
  have : So S n ≤ N.comap f := by
    unfold So
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv.1 hv.2
  exact this hc

lemma So_all {S : Set α} {c : T α n} (hc : c ∈ So S n) : c ∈ All S n :=
  Finsupp.supported_mono (fun _ hv => hv.2) hc

lemma strict_cons {a : α} {t : Fin n → α} (ht : StrictMono t) (h : ∀ i, a < t i) : StrictMono (Fin.cons a t : Fin (n+1) → α) := by
  intro i j hij
  refine Fin.cases (fun hij => ?_) (fun i hij => ?_) i hij
  · refine Fin.cases (fun h => absurd h (lt_irrefl _)) (fun j _ => by simpa using h j) j hij
  · refine Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) (fun j hij => by simpa using ht (Fin.succ_lt_succ_iff.mp hij)) j hij

lemma ins_So (v : α) : ∀ (n : ℕ) (t : Fin n → α), StrictMono t → ins v n t ∈ So (insert v (Set.range t)) (n+1) := by
  intro n
  induction n with
  | zero =>
    intro t _
    exact So_mem (fun i j h => absurd h (by rw [Fin.eq_zero i, Fin.eq_zero j]; exact lt_irrefl _)) (fun _ => Or.inl rfl)
  | succ n ih =>
    intro t ht
    have htl : StrictMono (Fin.tail t) := fun i j hij => ht (Fin.succ_lt_succ_iff.mpr hij)
    rw [ins]
    split_ifs with h1 h2
    · refine So_mem (strict_cons ht fun i => h1.trans_le (ht.monotone (Fin.zero_le i))) (fun i => ?_)
      exact Fin.cases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) i
    · exact Submodule.zero_mem _
    · have h3 : t 0 < v := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      refine Submodule.neg_mem _ (So_le _ (cone (t 0)) (fun w hw hw' => ?_) (ih _ htl))
      rw [cone_e]
      refine So_mem (strict_cons hw fun i => ?_) (fun i => ?_)
      · rcases hw' i with h | ⟨j, h⟩
        · rw [h]; exact h3
        · rw [← h]; exact ht (Fin.succ_pos j)
      · refine Fin.cases (Or.inr ⟨0, rfl⟩) (fun i => ?_) i
        rcases hw' i with h | ⟨j, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨j.succ, h⟩

lemma J_So {S : Set α} {v : α} (hv : v ∈ S) {c : T α n} (hc : c ∈ So S n) : J v n c ∈ So S (n+1) := by
  refine So_le _ _ (fun t ht ht' => ?_) hc
  rw [J, lft_e]
  refine Finsupp.supported_mono ?_ (ins_So v n t ht)
  rintro w ⟨h1, h2⟩
  refine ⟨h1, fun i => ?_⟩
  rcases h2 i with h | ⟨j, h⟩
  · rw [h]; exact hv
  · rw [← h]; exact ht' j

lemma d_J {S : Set α} (v : α) {c : T α (n+1)} (hc : c ∈ So S (n+1)) : d (n+1) (J v (n+1) c) + J v n (d n c) = c := by
  have : (d (n+1)).comp (J v (n+1)) c + (J v n).comp (d n) c - c ∈ (⊥ : Submodule ℝ (T α (n+1))) :=
    So_le ⊥ ((d (n+1)).comp (J v (n+1)) + (J v n).comp (d n) - LinearMap.id) (fun t ht _ => by
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Submodule.mem_bot]
      rw [d_J_e v n t ht, sub_self]) hc
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp this)

/-- signed sorting; repeated entries give zero -/
def ord : ∀ n, T α n →ₗ[ℝ] T α n
  | 0 => LinearMap.id
  | n+1 => lft fun t => J (t 0) n (ord n (e (Fin.tail t)))

lemma ord_cone (a : α) (c : T α n) : ord (n+1) (cone a c) = J a n (ord n c) := by
  have : (ord (n+1)).comp (cone a) = (J a n).comp (ord n) := by
    apply ext_e; intro t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cone_e, ord, lft_e]; simp
  exact congrArg (fun f => f c) this

lemma ord_So {S : Set α} : ∀ (n : ℕ) {c : T α n}, c ∈ All S n → ord n c ∈ So S n := by
  intro n
  induction n with
  | zero => intro c _; exact fun t _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro c hc
    refine All_le _ _ (fun t ht => ?_) hc
    rw [ord, lft_e]
    exact J_So (ht 0) (ih (e_mem fun i => ht _))

lemma d_ord : ∀ (n : ℕ) (c : T α (n+1)), d n (ord (n+1) c) = ord n (d n c) := by
  intro n
  induction n with
  | zero =>
    intro c
    have : (d 0).comp (ord 1) = (ord 0).comp (d (α := α) 0) := by
      apply ext_e; intro t
      rw [cons_eta, LinearMap.comp_apply, LinearMap.comp_apply, ord_cone, d_J0, d_cone0]
    exact congrArg (fun f => f c) this
  | succ n ih =>
    intro c
    have : (d (n+1)).comp (ord (n+2)) = (ord (n+1)).comp (d (α := α) (n+1)) := by
      apply ext_e; intro t
      rw [cons_eta, LinearMap.comp_apply, LinearMap.comp_apply, ord_cone, d_cone, map_sub, ord_cone, ← ih]
      exact eq_sub_of_add_eq (d_J (S := Set.univ) _ (ord_So _ (e_mem fun _ => trivial)))
    exact congrArg (fun f => f c) this

lemma ord_strict : ∀ (n : ℕ) (t : Fin n → α), StrictMono t → ord n (e t) = e t := by
  intro n
  induction n with
  | zero => intro t _; rfl
  | succ n ih =>
    intro t ht
    have htl : StrictMono (Fin.tail t) := fun i j hij => ht (Fin.succ_lt_succ_iff.mpr hij)
    rw [cons_eta, ord_cone, ih _ htl, J_lt]
    exact fun i => ht (Fin.succ_pos i)

end
end Tor
end

/-! ### Part: Prs -/
section
namespace Tor
open Finset OMA.S_mo_69819
noncomputable section
variable {α β γ α' β' : Type}

lemma pr_mp (f g : α → β) (f' g' : α' → β') (h : α → α') (k : β → β') (hf : ∀ x, k (f x) = f' (h x))
    (hg : ∀ x, k (g x) = g' (h x)) : ∀ (n : ℕ) (c : T α n), mp k (pr f g n c) = pr f' g' n (mp h c) := by
  intro n
  induction n with
  | zero => intro c; exact map_zero _
  | succ n ih =>
    intro c
    have : (mp k).comp (pr f g (n+1)) = (pr f' g' (n+1)).comp (mp h) := by
      apply ext_e
      intro v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mp_e, pr, pr, lft_e, lft_e, map_sub, mp_cone, ih, mp_e, mp_e, hf]
      congr 2
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [hf]
      · simp [hg]
    exact congrArg (fun f => f c) this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K)

def K2 (n : ℕ) : Set ((Fin (n+1) → ℝ) × ℝ) := stdSimplex ℝ (Fin (n+1)) ×ˢ Set.Icc 0 1
lemma cK2 (n : ℕ) : Convex ℝ (K2 n) := (Dn n).prod (convex_Icc 0 1)

def lv (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Dl n) : K2 n := ⟨(x.val, t), x.2, ht⟩
def i0 (n : ℕ) : Dl n → K2 n := lv n 0 ⟨le_rfl, zero_le_one⟩
def i1 (n : ℕ) : Dl n → K2 n := lv n 1 ⟨zero_le_one, le_rfl⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- vertices of a singular chain -/
def Vx : Chains X n →ₗ[ℝ] T X (n+1) := lf fun σ => e (σ ∘ Vt n)

lemma Vt_face (i : Fin (n+2)) (j : Fin (n+1)) : stdSimplex.map i.succAbove (Vt n j) = Vt (n+1) (i.succAbove j) :=
  stdSimplex.map_vertex _ _

lemma V_bd (c : Chains X (n+1)) : Vx (bd X n c) = d (n+1) (Vx c) := by
  have : Vx.comp (bd X n) = (d (n+1)).comp (Vx (X := X)) := by
    apply ext_sg
    intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, bd_sg, Vx, Vx, lf_sg, d_e, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, lf_sg]
    congr 2
    funext j
    exact congrArg σ (Vt_face i j)
  exact congrArg (fun f => f c) this

def fm (i : Fin (n+2)) : C(K2 n, K2 (n+1)) :=
  ⟨fun p => ⟨((stdSimplex.map i.succAbove (⟨p.val.1, p.2.1⟩ : Dl n)).val, p.val.2),
    (stdSimplex.map i.succAbove (⟨p.val.1, p.2.1⟩ : Dl n)).2, p.2.2⟩, by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
    exact continuous_subtype_val.comp ((stdSimplex.continuous_map i.succAbove).comp
      (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _))⟩

lemma fm_af (i : Fin (n+2)) : Af (cK2 n) (cK2 (n+1)) (fm i) := by
  intro m v x
  apply Subtype.ext
  apply Prod.ext
  · change FunOnFinite.linearMap ℝ ℝ i.succAbove (R (cK2 n) v x : (Fin (n+1) → ℝ) × ℝ).1 =
      (R (cK2 (n+1)) (fm i ∘ v) x : (Fin (n+2) → ℝ) × ℝ).1
    rw [R_val, R_val, Prod.fst_sum, Prod.fst_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Prod.smul_fst, map_smul, Prod.smul_fst]
    rfl
  · change (R (cK2 n) v x : (Fin (n+1) → ℝ) × ℝ).2 = (R (cK2 (n+1)) (fm i ∘ v) x : (Fin (n+2) → ℝ) × ℝ).2
    rw [R_val, R_val, Prod.snd_sum, Prod.snd_sum]
    rfl

lemma R_lv (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Dl n) : R (cK2 n) (lv n t ht ∘ Vt n) x = lv n t ht x := by
  apply Subtype.ext
  rw [R_val]
  apply Prod.ext
  · rw [Prod.fst_sum]
    have := congrArg Subtype.val (congrArg (fun f : C(Dl n, Dl n) => f x) (R_id (n := n)))
    exact this
  · rw [Prod.snd_sum]
    change ∑ i, x.val i • t = t
    rw [← Finset.sum_smul, x.2.2, one_smul]

lemma V_sg (σ : Simplex X n) : Vx (sg σ) = e (σ ∘ Vt n) := by rw [Vx, lf_sg]

lemma V_In {S : Set X} {c : Chains X n} (hc : c ∈ In S n) : Vx c ∈ All S (n+1) := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [Vx, lf_sg]
  exact e_mem fun i => hσ _

lemma ci (n : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Continuous (lv n t ht) :=
  Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _

/-- the two ends of a homotopy on a simplex -/
def nd0 (h : C(K2 n, Y)) : Simplex Y n := h.comp ⟨i0 n, ci _ _ _⟩
def nd1 (h : C(K2 n, Y)) : Simplex Y n := h.comp ⟨i1 n, ci _ _ _⟩

/-- prism operator of a family of homotopies -/
def Pr (h : ∀ n, Simplex X n → C(K2 n, Y)) (n : ℕ) : Chains X n →ₗ[ℝ] Chains Y (n+1) :=
  lf fun σ => push (h n σ) (re (cK2 n) (pr (i0 n) (i1 n) (n+1) (e (Vt n))))

lemma Pr_face (h : ∀ n, Simplex X n → C(K2 n, Y)) (σ : Simplex X (n+1)) (i : Fin (n+2))
    (hc : (h (n+1) σ).comp (fm i) = h n (face σ i)) :
    push (h (n+1) σ) (re (cK2 (n+1)) (pr (i0 (n+1)) (i1 (n+1)) (n+1) (e (Vt (n+1) ∘ i.succAbove)))) = Pr h n (sg (face σ i)) := by
  rw [Pr, lf_sg, ← hc, ← push_push, push_re _ _ _ (fm_af i),
    pr_mp (f := i0 n) (g := i1 n) (f' := i0 (n+1)) (g' := i1 (n+1)) (h := stdSimplex.map i.succAbove) (k := fm i)
      (hf := fun _ => rfl) (hg := fun _ => rfl), mp_e,
    show (stdSimplex.map i.succAbove) ∘ Vt n = Vt (n+1) ∘ i.succAbove from funext (Vt_face i)]

lemma bd_Pr (h : ∀ n, Simplex X n → C(K2 n, Y)) (σ : Simplex X (n+1))
    (hc : ∀ i, (h (n+1) σ).comp (fm i) = h n (face σ i)) :
    bd Y (n+1) (Pr h (n+1) (sg σ)) + Pr h n (bd X n (sg σ)) = sg (nd1 (h (n+1) σ)) - sg (nd0 (h (n+1) σ)) := by
  have h1 : Pr h n (bd X n (sg σ)) =
      push (h (n+1) σ) (re (cK2 (n+1)) (pr (i0 (n+1)) (i1 (n+1)) (n+1) (d (n+1) (e (Vt (n+1)))))) := by
    rw [bd_sg, d_e]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [Pr_face h σ i (hc i)]
  rw [h1, Pr, lf_sg, ← push_bd, ← re_d, ← map_add, ← map_add, d_pr, map_sub, map_sub, mp_e, mp_e, re_e, re_e,
    push_sg, push_sg]
  congr 2
  · ext x : 1
    exact congrArg _ (R_lv _ _ x)
  · ext x : 1
    exact congrArg _ (R_lv _ _ x)

lemma Pr_In (h : ∀ n, Simplex X n → C(K2 n, Y)) {S : Set Y} (σ : Simplex X n) (hS : ∀ p, h n σ p ∈ S) :
    Pr h n (sg σ) ∈ In S (n+1) := by
  rw [Pr, lf_sg]
  exact push_In (S := Set.univ) _ (fun p _ => hS p) (top_In _)

end
end Tor
end

/-! ### Part: Cpx -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section

/-- finitely many convex cells with vertex sets; the cells `c i` carry the top simplices `τ i`, the others lie in the ends `N q` -/
structure Cx (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (V I K Q : Type) [LinearOrder V] (n : ℕ) where
  X : Set E
  p : V → E
  C : K → Set E
  W : K → Set V
  N : Q → Set E
  c : I → K
  τ : I → Fin (n+2) → V
  s : I → ℝ
  conv : ∀ k, Convex ℝ (C k)
  sub : ∀ k, C k ⊆ X
  closed : ∀ k, IsClosed ((↑) ⁻¹' C k : Set X)
  cover : ∀ x ∈ X, ∃ k, x ∈ C k
  vert : ∀ k, ∀ v ∈ W k, p v ∈ C k
  star : ∀ x ∈ X, ∃ v, ∀ k, x ∈ C k → v ∈ W k
  ends : ∀ q, ∀ x ∈ N q, ∃ k, x ∈ C k ∧ C k ⊆ N q
  kind : ∀ k, (∃ i, k = c i) ∨ ∃ q, C k ⊆ N q
  rng : ∀ i, W (c i) = Set.range (τ i)
  mono : ∀ i, StrictMono (τ i)
  sq : ∀ i, s i = 1 ∨ s i = -1
  inj : Function.Injective τ
  big : ∀ i k, (∃ q, C k ⊆ N q) → ¬ Set.range (τ i) ⊆ W k
  fac : ∀ i (k : Fin (n+2)), (∃ j q, C j ⊆ N q ∧ ∀ l, τ i (k.succAbove l) ∈ W j) ∨
    ∃ i' k', (i', k') ≠ (i, k) ∧ τ i' ∘ k'.succAbove = τ i ∘ k.succAbove ∧
      s i * (-1)^k.val + s i' * (-1)^k'.val = 0 ∧
      ∀ i'' k'', τ i'' ∘ k''.succAbove = τ i ∘ k.succAbove → (i'', k'') = (i, k) ∨ (i'', k'') = (i', k')
  conn : ∀ g : I → ℝ, (∀ i k i' k', τ i' ∘ Fin.succAbove k' = τ i ∘ Fin.succAbove k →
    (¬ ∃ j q, C j ⊆ N q ∧ ∀ l, τ i (k.succAbove l) ∈ W j) → g i = g i') → ∀ i i', g i = g i'

section supp
variable {ι : Type}
/-- span of basis elements with a property -/
def Su (P : ι → Prop) : Submodule ℝ (ι →₀ ℝ) := Finsupp.supported ℝ ℝ {x | P x}

lemma Su_single {P : ι → Prop} {x : ι} (h : P x) : Finsupp.single x (1:ℝ) ∈ Su P := Finsupp.single_mem_supported ℝ _ h

lemma Su_le {P : ι → Prop} {M : Type*} [AddCommGroup M] [Module ℝ M] (N : Submodule ℝ M) (f : (ι →₀ ℝ) →ₗ[ℝ] M)
    (h : ∀ x, P x → f (Finsupp.single x 1) ∈ N) {c : ι →₀ ℝ} (hc : c ∈ Su P) : f c ∈ N := by
  have : Su P ≤ N.comap f := by
    unfold Su
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  exact this hc

lemma Su_eq {P : ι → Prop} {M : Type*} [AddCommGroup M] [Module ℝ M] (f g : (ι →₀ ℝ) →ₗ[ℝ] M)
    (h : ∀ x, P x → f (Finsupp.single x 1) = g (Finsupp.single x 1)) {c : ι →₀ ℝ} (hc : c ∈ Su P) : f c = g c := by
  have := Su_le (P := P) ⊥ (f - g) (fun x hx => by rw [LinearMap.sub_apply, h x hx, sub_self]; exact Submodule.zero_mem _) hc
  exact sub_eq_zero.mp ((Submodule.mem_bot ℝ).mp this)

lemma Su_mono {P P' : ι → Prop} (h : ∀ x, P x → P' x) {c : ι →₀ ℝ} (hc : c ∈ Su P) : c ∈ Su P' :=
  Finsupp.supported_mono (fun x hx => h x hx) hc

lemma Su_and {P P' : ι → Prop} {c : ι →₀ ℝ} (h : c ∈ Su P) (h' : c ∈ Su P') : c ∈ Su (fun x => P x ∧ P' x) :=
  fun x hx => ⟨h hx, h' hx⟩

lemma Su_iff {P : ι → Prop} {c : ι →₀ ℝ} : c ∈ Su P ↔ ∀ x, c x ≠ 0 → P x := by
  unfold Su; rw [Finsupp.mem_supported]
  exact ⟨fun h x hx => h (Finsupp.mem_support_iff.mpr hx), fun h x hx => h x (Finsupp.mem_support_iff.mp hx)⟩
end supp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V I K Q : Type} [LinearOrder V] {n : ℕ} (A : Cx E V I K Q n)

namespace Cx

/-- simplices inside one end -/
def nn {m : ℕ} (σ : Simplex A.X m) : Prop := ∃ q, ∀ x, (σ x : E) ∈ A.N q
/-- tuples of vertices of a cell -/
def tk {m : ℕ} (t : Fin m → V) : Prop := ∃ k, ∀ l, t l ∈ A.W k
/-- tuples of vertices of a cell in an end -/
def ou {m : ℕ} (t : Fin m → V) : Prop := ∃ k q, A.C k ⊆ A.N q ∧ ∀ l, t l ∈ A.W k

lemma ou_tk {m : ℕ} {t : Fin m → V} (h : A.ou t) : A.tk t := by obtain ⟨k, _, _, h⟩ := h; exact ⟨k, h⟩

def aff {m : ℕ} (t : Fin (m+1) → V) (x : Dl m) : E := ∑ i, x.val i • A.p (t i)

lemma aff_cont {m : ℕ} (t : Fin (m+1) → V) : Continuous (A.aff t) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

lemma aff_mem {m : ℕ} {t : Fin (m+1) → V} {k : K} (h : ∀ l, t l ∈ A.W k) (x : Dl m) : A.aff t x ∈ A.C k :=
  (A.conv k).sum_mem (fun i _ => x.2.1 i) x.2.2 (fun i _ => A.vert k _ (h i))

lemma aff_face {m : ℕ} (t : Fin (m+2) → V) (i : Fin (m+2)) (x : Dl m) :
    A.aff t (stdSimplex.map i.succAbove x) = A.aff (t ∘ i.succAbove) x := by
  have h := face_R (convex_univ (𝕜 := ℝ) (E := E)) (fun i => ⟨A.p (t i), trivial⟩) i
  exact congrArg Subtype.val (DFunLike.congr_fun h x)

open Classical in
/-- realization of tuples of vertices by affine simplices -/
def Rz (m : ℕ) : T V (m+1) →ₗ[ℝ] Chains A.X m :=
  lft fun t => if h : ∀ x, A.aff t x ∈ A.X then sg ⟨fun x => ⟨A.aff t x, h x⟩, (A.aff_cont t).subtype_mk _⟩ else 0

lemma Rz_e {m : ℕ} {t : Fin (m+1) → V} (h : ∀ x, A.aff t x ∈ A.X) :
    A.Rz m (e t) = sg ⟨fun x => ⟨A.aff t x, h x⟩, (A.aff_cont t).subtype_mk _⟩ := by
  rw [Rz, lft_e, dif_pos h]

lemma tk_X {m : ℕ} {t : Fin (m+1) → V} (h : A.tk t) (x) : A.aff t x ∈ A.X := by
  obtain ⟨k, h⟩ := h; exact A.sub k (A.aff_mem h x)

lemma tk_face {m : ℕ} {t : Fin (m+1) → V} (h : A.tk t) (i : Fin (m+1)) : A.tk (t ∘ i.succAbove) := by
  obtain ⟨k, h⟩ := h; exact ⟨k, fun l => h _⟩
lemma ou_face {m : ℕ} {t : Fin (m+1) → V} (h : A.ou t) (i : Fin (m+1)) : A.ou (t ∘ i.succAbove) := by
  obtain ⟨k, q, h', h⟩ := h; exact ⟨k, q, h', fun l => h _⟩

lemma Rz_d {m : ℕ} {c : T V (m+2)} (hc : c ∈ Su A.tk) : bd A.X m (A.Rz (m+1) c) = A.Rz m (d (m+1) c) := by
  refine Su_eq ((bd A.X m).comp (A.Rz (m+1))) ((A.Rz m).comp (d (m+1))) (fun t ht => ?_) hc
  change bd A.X m (A.Rz (m+1) (e t)) = A.Rz m (d (m+1) (e t))
  rw [A.Rz_e (A.tk_X ht), bd_sg, d_e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, A.Rz_e (A.tk_X (A.tk_face ht i))]
  congr 2
  ext x : 1
  exact Subtype.ext (A.aff_face t i x)

lemma Rz_ou {m : ℕ} {c : T V (m+1)} (hc : c ∈ Su A.ou) : A.Rz m c ∈ Su A.nn := by
  refine Su_le _ _ (fun t ht => ?_) hc
  change A.Rz m (e t) ∈ _
  rw [A.Rz_e (A.tk_X (A.ou_tk ht))]
  obtain ⟨k, q, h', h⟩ := ht
  exact Su_single ⟨q, fun x => h' (A.aff_mem h x)⟩

lemma d_ou {m : ℕ} {c : T V (m+1)} (hc : c ∈ Su A.ou) : d m c ∈ Su A.ou := by
  refine Su_le _ _ (fun t ht => ?_) hc
  change d m (e t) ∈ _
  rw [d_e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Su_single (A.ou_face ht i))

/-- open star of a vertex -/
def O (v : V) : Set A.X := {x | ∀ k, (x : E) ∈ A.C k → v ∈ A.W k}

lemma O_open [Finite K] (v : V) : IsOpen (A.O v) := by
  have : A.O v = ⋂ k : {k // v ∉ A.W k}, ((↑) ⁻¹' A.C k : Set A.X)ᶜ := by
    ext x
    simp only [O, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage, Subtype.forall]
    exact forall_congr' fun k => ⟨fun h a b => a (h b), fun h b => by_contra fun a => h a b⟩
  rw [this]
  exact isOpen_iInter_of_finite fun k => (A.closed k).isOpen_compl

/-- a vertex map adapted to a fine open cover -/
lemma exists_nu [Finite K] [Finite V] : ∃ (ν : A.X → V) (U : A.X → Set A.X), (∀ x, IsOpen (U x)) ∧ (∀ x, x ∈ U x) ∧
    ∀ x, ∀ y ∈ U x, ∀ z ∈ U x, y ∈ A.O (ν z) := by
  obtain ⟨F, hF, hc, hs⟩ := exists_iUnion_eq_closed_subset (u := A.O) (A.O_open) (fun x => Set.toFinite _)
    (Set.eq_univ_of_forall fun x => by
      obtain ⟨v, hv⟩ := A.star x x.2
      exact Set.mem_iUnion.mpr ⟨v, hv⟩)
  have h1 : ∀ x, ∃ v, x ∈ F v := fun x => Set.mem_iUnion.mp (hF ▸ Set.mem_univ x)
  choose ν hν using h1
  refine ⟨ν, fun x => (⋂ v : {v // x ∈ F v}, A.O v) ∩ ⋂ v : {v // x ∉ F v}, (F v)ᶜ, fun x => ?_, fun x => ?_, ?_⟩
  · exact IsOpen.inter (isOpen_iInter_of_finite fun v => A.O_open v) (isOpen_iInter_of_finite fun v => (hc v).isOpen_compl)
  · exact ⟨Set.mem_iInter.mpr fun v => hs _ v.2, Set.mem_iInter.mpr fun v => v.2⟩
  · intro x y hy z hz
    have : x ∈ F (ν z) := by
      by_contra h
      exact Set.mem_iInter.mp hz.2 ⟨ν z, h⟩ (hν z)
    exact Set.mem_iInter.mp hy.1 ⟨ν z, this⟩

end Cx
end
end Tor
end

/-! ### Part: Apx -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Cx
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V I K Q : Type} [LinearOrder V] {n : ℕ} (A : Cx E V I K Q n)

section nu
variable (ν : A.X → V)

/-- small simplices -/
def gd {m : ℕ} (σ : Simplex A.X m) : Prop := ∀ x y, σ x ∈ A.O (ν (σ y))

/-- vertex tuple of a simplex -/
def vt {m : ℕ} (σ : Simplex A.X m) : Fin (m+1) → V := ν ∘ σ ∘ Vt m

def Ap (m : ℕ) : Chains A.X m →ₗ[ℝ] T V (m+1) := (mp ν).comp Vx

lemma Ap_sg {m : ℕ} (σ : Simplex A.X m) : A.Ap ν m (sg σ) = e (A.vt ν σ) := by
  rw [Ap, LinearMap.comp_apply, V_sg, mp_e]; rfl

lemma Ap_bd {m : ℕ} (c : Chains A.X (m+1)) : A.Ap ν m (bd A.X m c) = d (m+1) (A.Ap ν (m+1) c) := by
  rw [Ap, Ap, LinearMap.comp_apply, LinearMap.comp_apply, V_bd, mp_d]

variable {ν}
lemma gd_face {m : ℕ} {σ : Simplex A.X (m+1)} (h : A.gd ν σ) (i : Fin (m+2)) : A.gd ν (face σ i) := fun _ _ => h _ _

lemma nn_face {m : ℕ} {σ : Simplex A.X (m+1)} (h : A.nn σ) (i : Fin (m+2)) : A.nn (face σ i) := by
  obtain ⟨q, h⟩ := h; exact ⟨q, fun _ => h _⟩

/-- the segment from a point of a small simplex to the affine simplex on its vertices -/
lemma gd_seg {m : ℕ} {σ : Simplex A.X m} (h : A.gd ν σ) (x : Dl m) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) {k : K} (hk : (σ x : E) ∈ A.C k) :
    (1 - t) • (σ x : E) + t • A.aff (A.vt ν σ) x ∈ A.C k :=
  A.conv k hk (A.aff_mem (fun _ => h _ _ k hk) x) (sub_nonneg.mpr ht.2) ht.1 (by ring)

lemma gd_segX {m : ℕ} {σ : Simplex A.X m} (h : A.gd ν σ) (x : Dl m) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1 - t) • (σ x : E) + t • A.aff (A.vt ν σ) x ∈ A.X := by
  obtain ⟨k, hk⟩ := A.cover _ (σ x).2
  exact A.sub k (A.gd_seg h x t ht hk)

lemma gd_tk {m : ℕ} {σ : Simplex A.X m} (h : A.gd ν σ) : A.tk (A.vt ν σ) := by
  obtain ⟨k, hk⟩ := A.cover _ (σ (Vt m 0)).2
  exact ⟨k, fun _ => h _ _ k hk⟩

lemma gd_ou {m : ℕ} {σ : Simplex A.X m} (h : A.gd ν σ) (h' : A.nn σ) : A.ou (A.vt ν σ) := by
  obtain ⟨q, hq⟩ := h'
  obtain ⟨k, hk, hN⟩ := A.ends q _ (hq (Vt m 0))
  exact ⟨k, q, hN, fun _ => h _ _ k hk⟩

variable (ν)
lemma proj1_cont (m : ℕ) : Continuous fun p : K2 m => (⟨p.val.1, p.2.1⟩ : Dl m) :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

open Classical in
def hh (m : ℕ) (σ : Simplex A.X m) : C(K2 m, A.X) :=
  if h : A.gd ν σ then
    ⟨fun p => ⟨(1 - p.val.2) • (σ ⟨p.val.1, p.2.1⟩ : E) + p.val.2 • A.aff (A.vt ν σ) ⟨p.val.1, p.2.1⟩, A.gd_segX h _ _ p.2.2⟩, by
      have h2 : Continuous fun p : K2 m => p.val.2 := continuous_snd.comp continuous_subtype_val
      apply Continuous.subtype_mk
      exact ((continuous_const.sub h2).smul (continuous_subtype_val.comp (σ.continuous.comp (proj1_cont m)))).add
        (h2.smul ((A.aff_cont _).comp (proj1_cont m)))⟩
  else σ.comp ⟨_, proj1_cont m⟩

variable {ν}
lemma hh_val {m : ℕ} {σ : Simplex A.X m} (h : A.gd ν σ) (p : K2 m) : (A.hh ν m σ p : E) =
    (1 - p.val.2) • (σ ⟨p.val.1, p.2.1⟩ : E) + p.val.2 • A.aff (A.vt ν σ) ⟨p.val.1, p.2.1⟩ := by
  rw [hh, dif_pos h]; rfl

lemma vt_face {m : ℕ} (σ : Simplex A.X (m+1)) (i : Fin (m+2)) : A.vt ν (face σ i) = A.vt ν σ ∘ i.succAbove := by
  funext j
  exact congrArg (ν ∘ σ) (Vt_face i j)

lemma hh_face {m : ℕ} {σ : Simplex A.X (m+1)} (h : A.gd ν σ) (i : Fin (m+2)) :
    (A.hh ν (m+1) σ).comp (fm i) = A.hh ν m (face σ i) := by
  ext p : 1
  apply Subtype.ext
  rw [A.hh_val (A.gd_face h i), vt_face, ← aff_face]
  exact A.hh_val h _

lemma hom {m : ℕ} {c : Chains A.X (m+1)} (hc : c ∈ Su (A.gd ν)) :
    bd A.X (m+1) (Pr (A.hh ν) (m+1) c) + Pr (A.hh ν) m (bd A.X m c) = A.Rz (m+1) (A.Ap ν (m+1) c) - c := by
  refine Su_eq ((bd A.X (m+1)).comp (Pr (A.hh ν) (m+1)) + (Pr (A.hh ν) m).comp (bd A.X m))
    ((A.Rz (m+1)).comp (A.Ap ν (m+1)) - LinearMap.id) (fun σ hσ => ?_) hc
  change bd A.X (m+1) (Pr (A.hh ν) (m+1) (sg σ)) + Pr (A.hh ν) m (bd A.X m (sg σ)) = A.Rz (m+1) (A.Ap ν (m+1) (sg σ)) - sg σ
  rw [bd_Pr _ _ (A.hh_face hσ), Ap_sg, A.Rz_e (A.tk_X (A.gd_tk hσ))]
  congr 2
  · ext x : 1
    apply Subtype.ext
    refine (A.hh_val hσ _).trans ?_
    change (1 - (1:ℝ)) • (σ x : E) + (1:ℝ) • A.aff _ x = _
    rw [sub_self, zero_smul, one_smul, zero_add]; rfl
  · ext x : 1
    apply Subtype.ext
    refine (A.hh_val hσ _).trans ?_
    change (1 - (0:ℝ)) • (σ x : E) + (0:ℝ) • A.aff _ x = _
    rw [sub_zero, zero_smul, one_smul, add_zero]

lemma Pr_nn {m : ℕ} {c : Chains A.X m} (hc : c ∈ Su (A.gd ν)) (hc' : c ∈ Su A.nn) : Pr (A.hh ν) m c ∈ Su A.nn := by
  refine Su_le _ _ (fun σ hσ => ?_) (Su_and hc hc')
  obtain ⟨h, q, hq⟩ := hσ
  refine Su_mono (P := fun σ : Simplex A.X (m+1) => ∀ x, σ x ∈ ((↑) ⁻¹' A.N q : Set A.X)) (P' := A.nn) (fun σ h => ⟨q, h⟩) (Pr_In (A.hh ν) σ fun p => ?_)
  rw [Set.mem_preimage, A.hh_val h]
  obtain ⟨k, hk, hN⟩ := A.ends q _ (hq ⟨p.val.1, p.2.1⟩)
  exact hN (A.gd_seg h _ _ p.2.2 hk)

lemma Ap_tk {m : ℕ} {c : Chains A.X m} (hc : c ∈ Su (A.gd ν)) : A.Ap ν m c ∈ Su A.tk := by
  refine Su_le _ _ (fun σ hσ => ?_) hc
  change A.Ap ν m (sg σ) ∈ _
  rw [Ap_sg]; exact Su_single (A.gd_tk hσ)

lemma Ap_ou {m : ℕ} {c : Chains A.X m} (hc : c ∈ Su (A.gd ν)) (hc' : c ∈ Su A.nn) : A.Ap ν m c ∈ Su A.ou := by
  refine Su_le _ _ (fun σ hσ => ?_) (Su_and hc hc')
  change A.Ap ν m (sg σ) ∈ _
  rw [Ap_sg]; exact Su_single (A.gd_ou hσ.1 hσ.2)

lemma bd_gd {m : ℕ} {c : Chains A.X (m+1)} (hc : c ∈ Su (A.gd ν)) : bd A.X m c ∈ Su (A.gd ν) := by
  refine Su_le _ _ (fun σ hσ => ?_) hc
  change bd A.X m (sg σ) ∈ _
  rw [bd_sg]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Su_single (A.gd_face hσ i))
end nu

lemma bd_nn {m : ℕ} {c : Chains A.X (m+1)} (hc : c ∈ Su A.nn) : bd A.X m c ∈ Su A.nn := by
  refine Su_le _ _ (fun σ hσ => ?_) hc
  change bd A.X m (sg σ) ∈ _
  rw [bd_sg]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Su_single (A.nn_face hσ i))

lemma nn_sup {m : ℕ} : (⨆ q, In ((↑) ⁻¹' A.N q : Set A.X) m) = Su A.nn := by
  apply le_antisymm
  · exact iSup_le fun q => fun c hc => Su_mono (P := fun σ : Simplex A.X m => ∀ x, σ x ∈ ((↑) ⁻¹' A.N q : Set A.X)) (fun σ h => ⟨q, h⟩) hc
  · intro c hc
    refine Su_le _ LinearMap.id (fun σ hσ => ?_) hc
    obtain ⟨q, h⟩ := hσ
    exact Submodule.mem_iSup_of_mem q (sg_mem h)

lemma Sd_nn {m : ℕ} (r : ℕ) {c : Chains A.X m} (hc : c ∈ Su A.nn) : ((Sd A.X m)^r) c ∈ Su A.nn := by
  rw [← nn_sup] at hc ⊢
  exact (iSup_le fun i c hc => Submodule.mem_iSup_of_mem i (Sd_pow_In hc r) :
      (⨆ q, In ((↑) ⁻¹' A.N q : Set A.X) m) ≤ (⨆ q, In ((↑) ⁻¹' A.N q : Set A.X) m).comap ((Sd A.X m)^r)) hc

/-- data of a good vertex map -/
structure Nu (ν : A.X → V) : Prop where
  small : ∀ {m : ℕ} (c : Chains A.X m), ∀ᶠ r in atTop, ((Sd A.X m)^r) c ∈ Su (A.gd ν)
  own : ∀ x, x ∈ A.O (ν x)

lemma exists_Nu [Finite K] [Finite V] : ∃ ν, A.Nu ν := by
  obtain ⟨ν, U, hU, hx, h⟩ := A.exists_nu
  refine ⟨ν, fun {m} c => ?_, fun x => h x x (hx x) x (hx x)⟩
  filter_upwards [small U hU (fun x _ => ⟨x, hx x⟩) (top_In c)] with r hr
  refine (iSup_le fun i => ?_ : (⨆ i, In (U i) m) ≤ Su (A.gd ν)) hr
  exact fun c hc => Su_mono (P := fun σ : Simplex A.X m => ∀ x, σ x ∈ U i) (fun σ hσ x y => h i _ (hσ x) _ (hσ y)) hc

end Cx
end
end Tor
end

/-! ### Part: Int -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
section
variable {ι κ : Type}
/-- integral coefficients -/
def Zc : AddSubgroup (ι →₀ ℝ) where
  carrier := {c | ∀ x, ∃ z : ℤ, c x = z}
  add_mem' := fun {a b} ha hb x => by
    obtain ⟨y, hy⟩ := ha x; obtain ⟨z, hz⟩ := hb x
    exact ⟨y + z, by rw [Finsupp.add_apply, hy, hz]; push_cast; rfl⟩
  zero_mem' := fun x => ⟨0, by simp⟩
  neg_mem' := fun {a} ha x => by
    obtain ⟨y, hy⟩ := ha x
    exact ⟨-y, by rw [Finsupp.neg_apply, hy]; push_cast; rfl⟩

lemma Zc_single (x : ι) : Finsupp.single x (1:ℝ) ∈ Zc := by
  classical
  intro y
  rw [Finsupp.single_apply]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

lemma Zc_smul (z : ℤ) {c : ι →₀ ℝ} (hc : c ∈ Zc) : (z:ℝ) • c ∈ Zc := fun x => by
  obtain ⟨y, hy⟩ := hc x
  exact ⟨z * y, by rw [Finsupp.smul_apply, hy, smul_eq_mul]; push_cast; rfl⟩

lemma Zc_sign (k : ℕ) {c : ι →₀ ℝ} (hc : c ∈ Zc) : ((-1:ℝ)^k) • c ∈ Zc := by
  have := Zc_smul ((-1)^k) hc
  push_cast at this; exact this

lemma Zc_map (f : (ι →₀ ℝ) →ₗ[ℝ] (κ →₀ ℝ)) (h : ∀ x, f (Finsupp.single x 1) ∈ Zc) {c : ι →₀ ℝ} (hc : c ∈ Zc) : f c ∈ Zc := by
  have h1 : f c = ∑ x ∈ c.support, c x • f (Finsupp.single x 1) := by
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1]
  refine AddSubgroup.sum_mem _ fun x _ => ?_
  obtain ⟨z, hz⟩ := hc x
  rw [hz]; exact Zc_smul z (h x)
end

variable {α β : Type}
lemma Zd {m} {c : T α (m+1)} (hc : c ∈ Zc) : d m c ∈ Zc := Zc_map _ (fun v => by
  change d m (e v) ∈ _
  rw [d_e]; exact AddSubgroup.sum_mem _ fun i _ => Zc_sign _ (Zc_single _)) hc
lemma Zcone {m} (a : α) {c : T α m} (hc : c ∈ Zc) : cone a c ∈ Zc := Zc_map _ (fun v => by
  change cone a (e v) ∈ _
  rw [cone_e]; exact Zc_single _) hc
lemma Zmp {m} (f : α → β) {c : T α m} (hc : c ∈ Zc) : mp f c ∈ Zc := Zc_map _ (fun v => by
  change mp f (e v) ∈ _
  rw [mp_e]; exact Zc_single _) hc
lemma Zsd (b : ∀ n, (Fin (n+1) → α) → α) : ∀ {m} {c : T α m}, c ∈ Zc → sd b m c ∈ Zc := by
  intro m
  induction m with
  | zero => intro c hc; exact hc
  | succ m ih =>
    intro c hc
    refine Zc_map _ (fun v => ?_) hc
    change sd b (m+1) (e v) ∈ _
    rw [sd_e]; exact Zcone _ (ih (Zd (Zc_single _)))
lemma Zpr (f g : α → β) : ∀ {m} {c : T α m}, c ∈ Zc → pr f g m c ∈ Zc := by
  intro m
  induction m with
  | zero => intro c hc; exact AddSubgroup.zero_mem _
  | succ m ih =>
    intro c hc
    refine Zc_map _ (fun v => ?_) hc
    change pr f g (m+1) (e v) ∈ _
    rw [pr, lft_e]; exact AddSubgroup.sub_mem _ (Zc_single _) (Zcone _ (ih (Zc_single _)))
lemma Zins [LinearOrder α] (v : α) : ∀ {m} (t : Fin m → α), ins v m t ∈ Zc := by
  intro m
  induction m with
  | zero => intro t; exact Zc_single _
  | succ m ih =>
    intro t
    rw [ins]
    split_ifs
    · exact Zc_single _
    · exact AddSubgroup.zero_mem _
    · exact AddSubgroup.neg_mem _ (Zcone _ (ih _))
lemma Zord [LinearOrder α] : ∀ {m} {c : T α m}, c ∈ Zc → ord m c ∈ Zc := by
  intro m
  induction m with
  | zero => intro c hc; exact hc
  | succ m ih =>
    intro c hc
    refine Zc_map _ (fun v => ?_) hc
    change ord (m+1) (e v) ∈ _
    rw [ord, lft_e]
    exact Zc_map _ (fun t => by change J _ _ (e t) ∈ _; rw [J, lft_e]; exact Zins _ _) (ih (Zc_single _))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
lemma Zpush {m} (f : C(X,Y)) {c : Chains X m} (hc : c ∈ Zc) : push f c ∈ Zc := Zc_map _ (fun v => by
  change push f (sg v) ∈ _
  rw [push_sg]; exact Zc_single _) hc
lemma Zbd {m} {c : Chains X (m+1)} (hc : c ∈ Zc) : bd X m c ∈ Zc := Zc_map _ (fun v => by
  change bd X m (sg v) ∈ _
  rw [bd_sg]; exact AddSubgroup.sum_mem _ fun i _ => Zc_sign _ (Zc_single _)) hc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma Zre {K : Set E} (hK : Convex ℝ K) {m} {c : T K (m+1)} (hc : c ∈ Zc) : re hK c ∈ Zc := Zc_map _ (fun v => by
  change re hK (e v) ∈ _
  rw [re_e]; exact Zc_single _) hc
lemma ZSd {m} {c : Chains X m} (hc : c ∈ Zc) : Sd X m c ∈ Zc := Zc_map _ (fun σ => by
  change Sd X m (sg σ) ∈ _
  rw [Sd, lf_sg]; exact Zpush _ (Zre _ (Zsd _ (Zc_single _)))) hc
lemma ZSdp {m} (r : ℕ) {c : Chains X m} (hc : c ∈ Zc) : ((Sd X m)^r) c ∈ Zc := by
  induction r with
  | zero => exact hc
  | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact ZSd ih
lemma ZPr (h : ∀ n, Simplex X n → C(K2 n, Y)) {m} {c : Chains X m} (hc : c ∈ Zc) : Pr h m c ∈ Zc := Zc_map _ (fun σ => by
  change Pr h m (sg σ) ∈ _
  rw [Pr, lf_sg]; exact Zpush _ (Zre _ (Zpr _ _ (Zc_single _)))) hc
variable {V I K Q : Type} [LinearOrder V] {n : ℕ} (A : Cx E V I K Q n)
lemma ZAp (ν : A.X → V) {m} {c : Chains A.X m} (hc : c ∈ Zc) : A.Ap ν m c ∈ Zc := Zc_map _ (fun σ => by
  change A.Ap ν m (sg σ) ∈ _
  rw [Cx.Ap_sg]; exact Zc_single _) hc
lemma ZRz {m} {c : T V (m+1)} (hc : c ∈ Zc) : A.Rz m c ∈ Zc := Zc_map _ (fun t => by
  change A.Rz m (e t) ∈ _
  rw [Cx.Rz, lft_e]; split_ifs
  · exact Zc_single _
  · exact AddSubgroup.zero_mem _) hc
end
end Tor
end

/-! ### Part: Top -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Cx
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V I K Q : Type} [LinearOrder V] {n : ℕ} (A : Cx E V I K Q n)

lemma rng_eq {m : ℕ} {t t' : Fin m → V} (h : StrictMono t) (h' : StrictMono t') (hs : Set.range t ⊆ Set.range t') : t = t' := by
  refine (h.range_inj h').mp (Set.eq_of_subset_of_ncard_le hs ?_)
  rw [← Set.image_univ, ← Set.image_univ, Set.ncard_image_of_injective _ h.injective, Set.ncard_image_of_injective _ h'.injective]

variable [Fintype I]

/-- combination of top simplices -/
def cmb (a : I → ℝ) : T V (n+2) := ∑ i, a i • e (A.τ i)

lemma cmb_at (a : I → ℝ) (i : I) : A.cmb a (A.τ i) = a i := by
  classical
  rw [cmb, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
  · simp [e]
  · intro j _ h
    simp [e, Finsupp.single_apply, A.inj.ne h]
  · simp

lemma cmb_ne (a : I → ℝ) {t : Fin (n+2) → V} (h : ∀ i, t ≠ A.τ i) : A.cmb a t = 0 := by
  classical
  rw [cmb, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [e, Finsupp.single_apply, (h i).symm]

lemma cmb_tk (a : I → ℝ) : A.cmb a ∈ Su A.tk :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Su_single ⟨A.c i, fun l => by rw [A.rng]; exact ⟨l, rfl⟩⟩)

lemma dec {c : T V (n+2)} (hc : c ∈ Su A.tk) (hs : c ∈ Su (fun t : Fin (n+2) → V => StrictMono t)) :
    c - A.cmb (fun i => c (A.τ i)) ∈ Su A.ou := by
  rw [Su_iff] at hc hs ⊢
  intro t ht
  rw [Finsupp.sub_apply] at ht
  by_cases h : ∃ i, t = A.τ i
  · obtain ⟨i, rfl⟩ := h
    rw [cmb_at, sub_self] at ht; exact absurd rfl ht
  · push Not at h
    rw [A.cmb_ne _ h, sub_zero] at ht
    obtain ⟨k, hk⟩ := hc t ht
    rcases A.kind k with ⟨i, rfl⟩ | ⟨q, hq⟩
    · refine absurd (rng_eq (hs t ht) (A.mono i) ?_) (h i)
      rw [← A.rng]; rintro _ ⟨l, rfl⟩; exact hk l
    · exact ⟨k, q, hq, hk⟩

lemma d_cmb (a : I → ℝ) (t : Fin (n+1) → V) [DecidableEq (Fin (n+1) → V)] : d (n+1) (A.cmb a) t =
    ∑ x : I × Fin (n+2), if A.τ x.1 ∘ x.2.succAbove = t then a x.1 * (-1)^x.2.val else 0 := by
  rw [cmb, map_sum, Finsupp.finset_sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, d_e, Finset.smul_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply, e, Finsupp.single_apply]
  split_ifs <;> simp

lemma d_cmb_two (a : I → ℝ) (i : I) (k : Fin (n+2)) (i' : I) (k' : Fin (n+2)) (hne : (i', k') ≠ (i, k))
    (he : A.τ i' ∘ k'.succAbove = A.τ i ∘ k.succAbove)
    (hu : ∀ i'' k'', A.τ i'' ∘ Fin.succAbove k'' = A.τ i ∘ k.succAbove → (i'', k'') = (i, k) ∨ (i'', k'') = (i', k')) :
    d (n+1) (A.cmb a) (A.τ i ∘ k.succAbove) = a i * (-1)^k.val + a i' * (-1)^k'.val := by
  classical
  rw [d_cmb, Finset.sum_eq_add (i, k) (i', k') hne.symm]
  · rw [if_pos rfl, if_pos he]
  · rintro ⟨i'', k''⟩ _ ⟨h1, h2⟩
    rw [if_neg]
    intro h
    rcases hu _ _ h with h | h
    · exact h1 h
    · exact h2 h
  · simp
  · simp

lemma d_s : d (n+1) (A.cmb A.s) ∈ Su A.ou := by
  classical
  rw [Su_iff]
  intro t ht
  by_contra hn
  apply ht
  by_cases h : ∃ i k, A.τ i ∘ Fin.succAbove k = t
  · obtain ⟨i, k, rfl⟩ := h
    rcases A.fac i k with ⟨j, q, h1, h2⟩ | ⟨i', k', hne, he, hs, hu⟩
    · exact absurd ⟨j, q, h1, h2⟩ hn
    · rw [A.d_cmb_two _ i k i' k' hne he hu, hs]
  · push Not at h
    rw [d_cmb]
    exact Finset.sum_eq_zero fun x _ => if_neg (h _ _)

lemma coef {a : I → ℝ} (ha : d (n+1) (A.cmb a) ∈ Su A.ou) : ∃ k : ℝ, ∀ i, a i = k * A.s i := by
  rw [Su_iff] at ha
  have hs : ∀ i, A.s i * A.s i = 1 := fun i => by rcases A.sq i with h | h <;> rw [h] <;> norm_num
  have hp : ∀ k : ℕ, ((-1:ℝ)^k) * (-1)^k = 1 := fun k => by rw [← mul_pow]; norm_num
  have h1 := A.conn (fun i => a i * A.s i) (by
    intro i k i₁ k₁ h hn
    rcases A.fac i k with h' | ⟨i', k', hne, he, hs', hu⟩
    · exact absurd h' hn
    · rcases hu _ _ h with h | h
      · rw [(Prod.mk.inj h).1]
      · rw [(Prod.mk.inj h).1]
        have h0 : a i * (-1)^k.val + a i' * (-1)^k'.val = 0 := by
          rw [← A.d_cmb_two _ i k i' k' hne he hu]
          by_contra h0
          exact hn (ha _ h0)
        have e1 : a i * (-1)^k.val = - (a i' * (-1)^k'.val) := by linarith
        have e2 : A.s i * (-1)^k.val = - (A.s i' * (-1)^k'.val) := by linarith
        calc a i * A.s i = (a i * (-1)^k.val) * (A.s i * (-1)^k.val) := by linear_combination (- a i * A.s i) * hp k
          _ = a i' * A.s i' := by rw [e1, e2]; linear_combination (a i' * A.s i') * hp k')
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => hI.elim i⟩
  · refine ⟨a i₀ * A.s i₀, fun i => ?_⟩
    have := h1 i₀ i
    rw [this, mul_assoc, hs, mul_one]

/-- the relative fundamental chain -/
def u0 : Chains A.X (n+1) := A.Rz (n+1) (A.cmb A.s)

lemma bd_u0 : bd A.X n A.u0 ∈ Su A.nn := by
  rw [u0, A.Rz_d (A.cmb_tk _)]; exact A.Rz_ou A.d_s

lemma u0_Z : A.u0 ∈ Zc := by
  refine ZRz A (AddSubgroup.sum_mem _ fun i _ => ?_)
  rcases A.sq i with h | h
  · rw [h, one_smul]; exact Zc_single _
  · rw [h, neg_one_smul]; exact AddSubgroup.neg_mem _ (Zc_single _)

lemma H_ord {m : ℕ} (P : (Fin m → V) → Prop) (P' : (Fin (m+1) → V) → Prop) (h : ∀ t, P t → ∀ w : Fin (m+1) → V, (∀ i, w i ∈ Set.range t) → P' w)
    {c : T V m} (hc : c ∈ Su P) : H ord m c ∈ Su P' := by
  refine Su_le _ _ (fun t ht => ?_) hc
  refine Su_mono (P := fun w => ∀ i, w i ∈ Set.range t) (fun w hw => h t ht w hw) ?_
  exact H_All ord (fun _ => True) (fun _ _ _ _ => trivial) (fun n v _ => So_all (ord_So n (e_mem fun i => ⟨i, rfl⟩))) m t trivial

lemma tk_sub {m m' : ℕ} (t : Fin m → V) (h : A.tk t) (w : Fin m' → V) (hw : ∀ i, w i ∈ Set.range t) : A.tk w := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun i => by obtain ⟨j, hj⟩ := hw i; rw [← hj]; exact hk j⟩
lemma ou_sub {m m' : ℕ} (t : Fin m → V) (h : A.ou t) (w : Fin m' → V) (hw : ∀ i, w i ∈ Set.range t) : A.ou w := by
  obtain ⟨k, q, hq, hk⟩ := h
  exact ⟨k, q, hq, fun i => by obtain ⟨j, hj⟩ := hw i; rw [← hj]; exact hk j⟩

lemma ord_Su {m : ℕ} (P : (Fin m → V) → Prop) (h : ∀ t, P t → ∀ w : Fin m → V, (∀ i, w i ∈ Set.range t) → P w)
    {c : T V m} (hc : c ∈ Su P) : ord m c ∈ Su P := by
  refine Su_le _ _ (fun t ht => ?_) hc
  refine Su_mono (P := fun w => ∀ i, w i ∈ Set.range t) (fun w hw => h t ht w hw) ?_
  exact So_all (ord_So m (e_mem fun i => ⟨i, rfl⟩))

/-- tuple chains: a relative cycle is a multiple of the fundamental combination -/
lemma tup_rel {c : T V (n+2)} (hc : c ∈ Su A.tk) (hd : d (n+1) c ∈ Su A.ou) :
    ∃ k : ℝ, ∃ b ∈ Su A.tk, ∃ f ∈ Su A.ou, c = k • A.cmb A.s + d (n+2) b + f ∧ (c ∈ Zc → ∃ z : ℤ, k = z) := by
  have h1 := d_H ord (fun _ => rfl) (fun n c => d_ord n c) (n+1) c
  have h2 : ord (n+2) c ∈ Su A.tk := ord_Su _ (A.tk_sub) hc
  have h3 := A.dec h2 (Su_mono (fun _ h => h.1) (ord_So (S := Set.univ) _ (fun _ _ _ => trivial)))
  set a := fun i => ord (n+2) c (A.τ i) with ha
  have h4 : d (n+1) (A.cmb a) ∈ Su A.ou := by
    have : d (n+1) (A.cmb a) = ord (n+1) (d (n+1) c) - d (n+1) (ord (n+2) c - A.cmb a) := by
      rw [map_sub, d_ord]; abel
    rw [this]
    exact Submodule.sub_mem _ (ord_Su _ (A.ou_sub) hd) (A.d_ou h3)
  obtain ⟨k, hk⟩ := A.coef h4
  have h5 : A.cmb a = k • A.cmb A.s := by
    rw [cmb, cmb, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hk, smul_smul]
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · have h6 : ∀ a, A.cmb a = 0 := fun a => by rw [cmb]; exact Finset.sum_of_isEmpty _
    refine ⟨0, - H ord (n+2) c, Submodule.neg_mem _ (H_ord _ _ (A.tk_sub) hc),
      (ord (n+2) c - A.cmb a) - H ord (n+1) (d (n+1) c),
      Submodule.sub_mem _ h3 (H_ord _ _ (A.ou_sub) hd), ?_, fun _ => ⟨0, by simp⟩⟩
    rw [h6, h6, smul_zero, map_neg, eq_sub_of_add_eq h1]; abel
  · refine ⟨k, - H ord (n+2) c, Submodule.neg_mem _ (H_ord _ _ (A.tk_sub) hc),
      (ord (n+2) c - A.cmb a) - H ord (n+1) (d (n+1) c),
      Submodule.sub_mem _ h3 (H_ord _ _ (A.ou_sub) hd), ?_, fun hZ => ?_⟩
    · rw [← h5, map_neg, eq_sub_of_add_eq h1]; abel
    · obtain ⟨z, hz⟩ := Zord hZ (A.τ i₀)
      have h7 : (z:ℝ) = k * A.s i₀ := by rw [← hz]; exact hk i₀
      rcases A.sq i₀ with h | h
      · exact ⟨z, by rw [h7, h, mul_one]⟩
      · exact ⟨-z, by push_cast; rw [h7, h]; ring⟩

/-- relative cycles are multiples of the fundamental chain -/
theorem rel [Finite K] [Finite V] {u : Chains A.X (n+1)} (hu : bd A.X n u ∈ Su A.nn) :
    ∃ k : ℝ, ∃ b, ∃ f ∈ Su A.nn, u = k • A.u0 + bd A.X (n+1) b + f ∧ (u ∈ Zc → ∃ z : ℤ, k = z) := by
  obtain ⟨ν, hν⟩ := A.exists_Nu
  obtain ⟨r, hr⟩ := (hν.small u).exists
  set w := ((Sd A.X (n+1))^r) u with hw
  obtain ⟨b₁, f₁, hf₁, h₁⟩ := Sd_rel' (S := fun q => ((↑) ⁻¹' A.N q : Set A.X)) r (c := u) (by rw [nn_sup]; exact hu)
  rw [nn_sup] at hf₁
  have hbw : bd A.X n w ∈ Su A.nn := by rw [hw, bd_Sd_pow]; exact A.Sd_nn r hu
  have h₂ := A.hom hr
  have hc := A.Ap_tk hr
  have hd : d (n+1) (A.Ap ν (n+1) w) ∈ Su A.ou := by
    rw [← Ap_bd]; exact A.Ap_ou (A.bd_gd hr) hbw
  obtain ⟨k, b₂, hb₂, f₂, hf₂, h₃, hZ⟩ := A.tup_rel hc hd
  refine ⟨k, b₁ - Pr (A.hh ν) (n+1) w + A.Rz (n+2) b₂, f₁ - Pr (A.hh ν) n (bd A.X n w) + A.Rz (n+1) f₂,
    Submodule.add_mem _ (Submodule.sub_mem _ hf₁ (A.Pr_nn (A.bd_gd hr) hbw)) (A.Rz_ou hf₂), ?_, fun h => hZ (ZAp A ν (ZSdp r h))⟩
  have h4 : A.Rz (n+1) (A.Ap ν (n+1) w) = k • A.u0 + bd A.X (n+1) (A.Rz (n+2) b₂) + A.Rz (n+1) f₂ := by
    rw [h₃, map_add, map_add, map_smul, A.Rz_d hb₂]; rfl
  have h5 : u = (u - w) + w := by abel
  have h6 : w = A.Rz (n+1) (A.Ap ν (n+1) w) - (bd A.X (n+1) (Pr (A.hh ν) (n+1) w) + Pr (A.hh ν) n (bd A.X n w)) := by rw [h₂]; abel
  rw [h₁] at h5
  rw [h5]
  nth_rewrite 1 [h6]
  rw [h4, map_add, map_sub]; abel

end Cx
end
end Tor
end

/-! ### Part: Ndg -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section

lemma sd_All {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {S : Set E} (hS : Convex ℝ S) :
    ∀ (m : ℕ) {c : T K m}, c ∈ All ((↑) ⁻¹' S : Set K) m → sd (bary hK) m c ∈ All ((↑) ⁻¹' S : Set K) m := by
  intro m
  induction m with
  | zero => intro c hc; exact hc
  | succ m ih =>
    intro c hc
    refine All_le _ _ (fun v hv => ?_) hc
    rw [sd_e]
    exact cone_All (S := ((↑) ⁻¹' S : Set K)) (bary_mem hK hS v hv) (ih (d_All (e_mem hv)))

lemma sdp_All {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {S : Set E} (hS : Convex ℝ S)
    (m r : ℕ) {c : T K m} (hc : c ∈ All ((↑) ⁻¹' S : Set K) m) : ((sd (bary hK) m)^r) c ∈ All ((↑) ⁻¹' S : Set K) m := by
  induction r with
  | zero => exact hc
  | succ r ih => rw [pow_succ', Module.End.mul_apply]; exact sd_All hK hS m ih

lemma Vx_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m : ℕ} (f : C(X,Y)) (c : Chains X m) :
    Vx (push f c) = mp f (Vx c) := by
  have : Vx.comp (push (n := m) f) = (mp f).comp Vx := by
    apply ext_sg; intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, push_sg, V_sg, V_sg, mp_e]; rfl
  exact congrArg (fun f => f c) this

lemma Vx_re {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K) {m : ℕ} (c : T K (m+1)) : Vx (re hK c) = c := by
  have : Vx.comp (re hK) = (LinearMap.id : T K (m+1) →ₗ[ℝ] _) := by
    apply ext_e
    intro v
    rw [LinearMap.comp_apply, re_e, V_sg, LinearMap.id_apply]
    congr 1
    funext j
    exact R_Vt hK v j
  exact congrArg (fun f => f c) this

namespace Cx
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V I K Q : Type} [LinearOrder V] {n : ℕ} (A : Cx E V I K Q n)

abbrev Un (E : Type) := (Set.univ : Set E)
lemma cu : Convex ℝ (Un E) := convex_univ

open Classical in
/-- subdivide and approximate, on vertex tuples -/
def gg (ν : A.X → V) (v0 : V) (r : ℕ) (m : ℕ) : T V m →ₗ[ℝ] T V m :=
  ((mp fun x : Un E => if h : (x:E) ∈ A.X then ν ⟨x, h⟩ else v0).comp ((sd (bary cu) m)^r)).comp (mp fun v => (⟨A.p v, trivial⟩ : Un E))

lemma gg0 (ν : A.X → V) (v0 : V) (r : ℕ) (c : T V 0) : A.gg ν v0 r 0 c = c := by
  have h : ∀ (r : ℕ) (c : T (Un E) 0), ((sd (bary cu) 0)^r) c = c := by
    intro r c
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ', Module.End.mul_apply, ih]; rfl
  have : A.gg ν v0 r 0 = LinearMap.id := by
    apply ext_e; intro t
    rw [gg, LinearMap.comp_apply, LinearMap.comp_apply, h, mp_e, mp_e, LinearMap.id_apply]
    congr 1; funext i; exact i.elim0
  rw [this]; rfl

lemma d_sdp {K : Set E} (hK : Convex ℝ K) (m r : ℕ) (c : T K (m+1)) : d m (((sd (bary hK) (m+1))^r) c) = ((sd (bary hK) m)^r) (d m c) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', Module.End.mul_apply, d_sd, ih, pow_succ', Module.End.mul_apply]

lemma d_gg (ν : A.X → V) (v0 : V) (r m : ℕ) (c : T V (m+1)) : d m (A.gg ν v0 r (m+1) c) = A.gg ν v0 r m (d m c) := by
  rw [gg, gg, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← mp_d, d_sdp, mp_d]

lemma mp_sdp {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {K : Set E} {K' : Set E'} (hK : Convex ℝ K) (hK' : Convex ℝ K') (f : K → K') (hf : Af hK hK' f)
    (m r : ℕ) (c : T K m) : mp f (((sd (bary hK) m)^r) c) = ((sd (bary hK') m)^r) (mp f c) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', Module.End.mul_apply, mp_sd _ (bary hK') _ (bary_af _ _ _ hf), ih, pow_succ', Module.End.mul_apply]

lemma Ap_Sd_Rz (ν : A.X → V) (v0 : V) (r m : ℕ) {t : Fin (m+1) → V} (ht : A.tk t) :
    A.Ap ν m (((Sd A.X m)^r) (A.Rz m (e t))) = A.gg ν v0 r (m+1) (e t) := by
  classical
  have hX := A.tk_X ht
  obtain ⟨k, hk⟩ := ht
  let j : C(A.C k, A.X) := ⟨fun x => ⟨x, A.sub k x.2⟩, continuous_subtype_val.subtype_mk _⟩
  let w : Fin (m+1) → A.C k := fun l => ⟨A.p (t l), A.vert k _ (hk l)⟩
  have h1 : A.Rz m (e t) = push j (re (A.conv k) (e w)) := by
    rw [A.Rz_e hX, re_e, push_sg]; rfl
  have h2 : ∀ r, ((Sd A.X m)^r) (push j (re (A.conv k) (e w))) = push j (re (A.conv k) (((sd (bary (A.conv k)) (m+1))^r) (e w))) := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, ← Sd_push, Sd_re, pow_succ', Module.End.mul_apply]
  let i' : A.C k → Un E := fun x => ⟨x, trivial⟩
  have hi : Af (A.conv k) cu i' := fun m v x => rfl
  have h3 : (mp fun v => (⟨A.p v, trivial⟩ : Un E)) (e t) = mp i' (e w) := by rw [mp_e, mp_e]; rfl
  rw [h1, h2, Ap, LinearMap.comp_apply, Vx_push, Vx_re, mp_mp, gg, LinearMap.comp_apply, LinearMap.comp_apply, h3, ← mp_sdp _ _ _ hi, mp_mp]
  congr 2
  funext x
  simp only [Function.comp_apply]
  rw [dif_pos (show ((i' x : Un E) : E) ∈ A.X from A.sub k x.2)]; rfl

lemma face_rng (i : I) (k : Fin (n+2)) {t : Fin m → V} (h1 : Set.range t ⊆ Set.range (A.τ i)) (h2 : A.τ i k ∉ Set.range t) :
    ∀ l, ∃ l', t l = A.τ i (k.succAbove l') := by
  intro l
  obtain ⟨a, ha⟩ := h1 ⟨l, rfl⟩
  have : a ≠ k := fun h => h2 ⟨l, by rw [← ha, h]⟩
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq this
  exact ⟨b, by rw [hb, ha]⟩

/-- Sperner property of the vertex map on a top cell -/
lemma sperner {ν : A.X → V} (hν : A.Nu ν) (i : I) {m : ℕ} (t : Fin m → V) (ht : Set.range t ⊆ Set.range (A.τ i))
    (x : A.X) (hx : (x : E) ∈ convexHull ℝ (A.p '' Set.range t)) : ν x ∈ Set.range t := by
  have hull : ∀ k, (∀ l, t l ∈ A.W k) → (x:E) ∈ A.C k := fun k hk =>
    convexHull_min (by rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩; exact A.vert k _ (hk l)) (A.conv k) hx
  have h1 := hν.own x (A.c i) (hull _ fun l => by rw [A.rng]; exact ht ⟨l, rfl⟩)
  rw [A.rng] at h1
  obtain ⟨k, hk⟩ := h1
  by_contra hn
  rw [← hk] at hn
  have hl := A.face_rng i k ht hn
  rcases A.fac i k with ⟨j, q, h1, h2⟩ | ⟨i', k', hne, he, hs', hu⟩
  · have h3 := hν.own x j (hull j fun l => by obtain ⟨l', h⟩ := hl l; rw [h]; exact h2 l')
    rw [← hk] at h3
    refine A.big i j ⟨q, h1⟩ ?_
    rintro _ ⟨a, rfl⟩
    by_cases h : a = k
    · rw [h]; exact h3
    · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h
      rw [← hb]; exact h2 b
  · have he' : ∀ l, A.τ i' (k'.succAbove l) = A.τ i (k.succAbove l) := fun l => congrFun he l
    have h3 := hν.own x (A.c i') (hull _ fun l => by
      obtain ⟨l', h⟩ := hl l; rw [h, A.rng, ← he']; exact ⟨_, rfl⟩)
    rw [← hk, A.rng] at h3
    have h4 : A.τ i = A.τ i' := rng_eq (A.mono i) (A.mono i') (by
      rintro _ ⟨a, rfl⟩
      by_cases h : a = k
      · rw [h]; exact h3
      · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq h
        rw [← hb, ← he']; exact ⟨_, rfl⟩)
    have h5 := A.inj h4
    subst h5
    apply hne
    congr 1
    apply Fin.succAbove_left_injective
    funext l
    exact (A.mono i).injective (he' l)

lemma gg_rng {ν : A.X → V} (hν : A.Nu ν) (v0 : V) (r : ℕ) (i : I) (m : ℕ) (t : Fin m → V) (ht : Set.range t ⊆ Set.range (A.τ i)) :
    A.gg ν v0 r m (e t) ∈ All (Set.range t) m := by
  classical
  rw [gg, LinearMap.comp_apply, LinearMap.comp_apply, mp_e]
  have h0 : (e ((fun v => (⟨A.p v, trivial⟩ : Un E)) ∘ t)) ∈ All ((↑) ⁻¹' convexHull ℝ (A.p '' Set.range t) : Set (Un E)) m :=
    e_mem fun l => subset_convexHull ℝ (A.p '' Set.range t) (Set.mem_image_of_mem A.p (Set.mem_range_self l))
  have h1 := sdp_All cu (convex_convexHull ℝ (A.p '' Set.range t)) m r h0
  refine mp_All (fun x hx => ?_) h1
  have hX : (x:E) ∈ A.X := A.sub (A.c i) (convexHull_min (by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    exact A.vert _ _ (by rw [A.rng]; exact ht ⟨l, rfl⟩)) (A.conv _) hx)
  rw [dif_pos hX]
  exact A.sperner hν i t ht ⟨x, hX⟩ hx

/-- coefficient of a top simplex after sorting -/
def phi (i : I) : T V (n+2) →ₗ[ℝ] ℝ := (Finsupp.lapply (A.τ i)).comp (ord (n+2))

lemma phi_zero (i : I) {S : Set V} (hS : ¬ Set.range (A.τ i) ⊆ S) {c : T V (n+2)} (hc : c ∈ All S (n+2)) : A.phi i c = 0 := by
  by_contra h
  apply hS
  rintro _ ⟨l, rfl⟩
  have h2 : ord (n+2) c ∈ Su (fun t : Fin (n+2) → V => ∀ i, t i ∈ S) := So_all (ord_So _ hc)
  exact Su_iff.mp h2 (A.τ i) h l

lemma phi_ou (i : I) {c : T V (n+2)} (hc : c ∈ Su A.ou) : A.phi i c = 0 := by
  refine (Submodule.mem_bot ℝ).mp (Su_le ⊥ (A.phi i) (fun t ht => ?_) hc)
  obtain ⟨k, q, hq, hk⟩ := ht
  exact (Submodule.mem_bot ℝ).mpr (A.phi_zero i (A.big i k ⟨q, hq⟩) (e_mem hk))

variable [Fintype I]
lemma phi_d (i : I) {c : T V (n+3)} (hc : c ∈ Su A.tk) : A.phi i (d (n+2) c) = 0 := by
  have h1 : ord (n+3) c ∈ Su A.ou := by
    have h2 := ord_Su _ (A.tk_sub) hc
    have h3 : ord (n+3) c ∈ Su (fun t : Fin (n+3) → V => StrictMono t) :=
      Su_mono (fun _ h => h.1) (ord_So (S := Set.univ) _ (fun _ _ _ => trivial))
    refine Su_mono (fun t ht => ?_) (Su_and h2 h3)
    obtain ⟨⟨k, hk⟩, hm⟩ := ht
    rcases A.kind k with ⟨i, rfl⟩ | ⟨q, hq⟩
    · exfalso
      rw [A.rng] at hk
      choose f hf using hk
      have : Function.Injective f := fun a b h => hm.injective (by rw [← hf, ← hf, h])
      have := Fintype.card_le_of_injective f this
      simp at this
    · exact ⟨k, q, hq, hk⟩
  have h4 := A.d_ou h1
  rw [d_ord] at h4
  rw [phi, LinearMap.comp_apply, Finsupp.lapply_apply]
  by_contra h
  obtain ⟨k, q, hq, hk⟩ := Su_iff.mp h4 _ h
  exact A.big i k ⟨q, hq⟩ (by rintro _ ⟨l, rfl⟩; exact hk l)

/-- the fundamental chain is not a relative boundary -/
theorem nbd [Finite K] [Finite V] (i : I) (b : Chains A.X (n+2)) {f : Chains A.X (n+1)} (hf : f ∈ Su A.nn) :
    A.u0 ≠ bd A.X (n+1) b + f := by
  classical
  intro h
  obtain ⟨ν, hν⟩ := A.exists_Nu
  obtain ⟨r, hb, hf'⟩ := ((hν.small b).and (hν.small f)).exists
  have h0 : A.phi i (A.Ap ν (n+1) (((Sd A.X (n+1))^r) A.u0)) = 0 := by
    rw [h, map_add, map_add, map_add, ← bd_Sd_pow, Ap_bd, A.phi_d i (A.Ap_tk hb), A.phi_ou i (A.Ap_ou hf' (A.Sd_nn r hf)), add_zero]
  have h1 : ∀ j, A.phi i (A.Ap ν (n+1) (((Sd A.X (n+1))^r) (A.Rz (n+1) (e (A.τ j))))) = if j = i then 1 else 0 := by
    intro j
    rw [A.Ap_Sd_Rz ν (A.τ i 0) r (n+1) ⟨A.c j, fun l => by rw [A.rng]; exact ⟨l, rfl⟩⟩]
    split_ifs with hj
    · subst hj
      have h2 := d_H (A.gg ν (A.τ j 0) r) (A.gg0 ν _ r) (fun n c => A.d_gg ν _ r n c) (n+1) (e (A.τ j))
      have hs := H_All (A.gg ν (A.τ j 0) r) (fun S => S ⊆ Set.range (A.τ j)) (fun _ _ h h' => h.trans h') (fun n v hv => A.gg_rng hν _ r j n v hv)
      have h3 : A.phi j (d (n+2) (H (A.gg ν (A.τ j 0) r) (n+2) (e (A.τ j)))) = 0 := by
        refine A.phi_d j ?_
        refine Su_mono (P := fun t : Fin (n+3) → V => ∀ i, t i ∈ Set.range (A.τ j)) (fun t ht => ⟨A.c j, fun l => by rw [A.rng]; exact ht l⟩) (hs _ _ subset_rfl)
      have h4 : A.phi j (H (A.gg ν (A.τ j 0) r) (n+1) (d (n+1) (e (A.τ j)))) = 0 := by
        rw [d_e, map_sum, map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [map_smul, map_smul, A.phi_zero j (S := Set.range (A.τ j ∘ k.succAbove)) ?_ (hs _ _ (Set.range_comp_subset_range _ _)), smul_zero]
        intro hh
        obtain ⟨l, hl⟩ := hh ⟨k, rfl⟩
        exact Fin.succAbove_ne k l ((A.mono j).injective hl)
      have h5 : A.phi j (e (A.τ j)) = 1 := by
        rw [phi, LinearMap.comp_apply, ord_strict _ _ (A.mono j), Finsupp.lapply_apply, e, Finsupp.single_eq_same]
      have h6 := congrArg (A.phi j) (eq_add_of_sub_eq h2.symm)
      rw [h6, map_add, map_add, h3, h4, h5]; norm_num
    · refine A.phi_zero i ?_ (A.gg_rng hν _ r j _ _ subset_rfl)
      intro hh
      exact hj (A.inj (rng_eq (A.mono i) (A.mono j) hh)).symm
  rw [u0, cmb] at h0
  simp only [map_sum, map_smul, h1] at h0
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, smul_zero]) (by simp), if_pos rfl, smul_eq_mul, mul_one] at h0
  rcases A.sq i with h | h <;> rw [h] at h0 <;> norm_num at h0

end Cx
end
end Tor
end

/-! ### Part: Lfc -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- a simplex meets a set -/
def hit (K : Set X) (σ : Simplex X n) : Prop := ∃ t, σ t ∈ K

lemma hit_face {K : Set X} {σ : Simplex X (n+1)} {i : Fin (n+2)} (h : hit K (face σ i)) : hit K σ := by
  obtain ⟨t, h⟩ := h; exact ⟨_, h⟩

lemma hit_range (σ : Simplex X n) : hit (Set.range σ) σ := ⟨Vt n 0, ⟨_, rfl⟩⟩

lemma cpt_range (σ : Simplex X n) : IsCompact (Set.range σ) := isCompact_range σ.continuous

lemma fin_lf (c : Chains X n) : IsLocallyFinite (c : Simplex X n → ℝ) := fun _ _ =>
  (c.finite_support).subset fun σ h => h.1

open Classical in
lemma bd_apply (c : Chains X (n+1)) (τ : Simplex X n) : bd X n c τ =
    ∑ i : Fin (n+2), (-1:ℝ)^i.val * ∑ σ ∈ c.support, if face σ i = τ then c σ else 0 := by
  have h1 : bd X n c = ∑ σ ∈ c.support, c σ • bd X n (sg σ) := by
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← map_smul, sg, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h1, Finsupp.finset_sum_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finsupp.smul_apply, bd_sg, Finsupp.finset_sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, sg, Finsupp.single_apply]
  split_ifs <;> simp [mul_comm]

lemma bdry_fin (c : Chains X (n+1)) : boundary (c : Simplex X (n+1) → ℝ) = bd X n c := by
  classical
  funext τ
  rw [bd_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine (tsum_subtype {σ : Simplex X (n+1) | face σ i = τ} (fun σ => c σ)).trans ?_
  rw [tsum_eq_sum (s := c.support)]
  · rfl
  · intro σ hσ
    rw [Finsupp.notMem_support_iff] at hσ
    rw [Set.indicator_apply]; split_ifs <;> simp [hσ]

/-- the boundary at a simplex depends only on nearby coefficients -/
lemma bdry_loc {c c' : Chain X (n+1)} {τ : Simplex X n} (h : ∀ σ i, face σ i = τ → c σ = c' σ) : boundary c τ = boundary c' τ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact tsum_congr fun σ => h σ i σ.2

open Classical in
/-- the finite part of a chain meeting a compact set -/
def cut {c : Chain X n} (hc : IsLocallyFinite c) {K : Set X} (hK : IsCompact K) : Chains X n :=
  Finsupp.onFinset (hc K hK).toFinset (fun σ => if hit K σ then c σ else 0) (fun σ h => by
    rw [Set.Finite.mem_toFinset]
    by_cases hh : hit K σ
    · rw [if_pos hh] at h; exact ⟨h, hh⟩
    · rw [if_neg hh] at h; exact absurd rfl h)

lemma cut_hit {c : Chain X n} (hc : IsLocallyFinite c) {K : Set X} (hK : IsCompact K) {σ : Simplex X n} (h : hit K σ) :
    cut hc hK σ = c σ := by
  classical
  change (if hit K σ then c σ else 0) = _; rw [if_pos h]

lemma cut_not {c : Chain X n} (hc : IsLocallyFinite c) {K : Set X} (hK : IsCompact K) {σ : Simplex X n} (h : ¬ hit K σ) :
    cut hc hK σ = 0 := by
  classical
  change (if hit K σ then c σ else 0) = _; rw [if_neg h]

lemma cut_ne {c : Chain X n} (hc : IsLocallyFinite c) {K : Set X} (hK : IsCompact K) {σ : Simplex X n} (h : cut hc hK σ ≠ 0) :
    hit K σ ∧ c σ ≠ 0 := by
  by_cases h' : hit K σ
  · exact ⟨h', by rwa [cut_hit hc hK h'] at h⟩
  · exact absurd (cut_not hc hK h') h

lemma bdry_cut {c : Chain X (n+1)} (hc : IsLocallyFinite c) {K : Set X} (hK : IsCompact K) {τ : Simplex X n} (h : hit K τ) :
    boundary c τ = bd X n (cut hc hK) τ := by
  rw [← bdry_fin]
  refine bdry_loc fun σ i hi => (cut_hit hc hK ?_).symm
  rw [← hi] at h; exact hit_face h

lemma lf_add {c c' : Chain X n} (h : IsLocallyFinite c) (h' : IsLocallyFinite c') : IsLocallyFinite (c + c') := fun K hK =>
  ((h K hK).union (h' K hK)).subset fun σ hσ => by
    by_cases h0 : c σ = 0
    · refine Or.inr ⟨fun h1 => hσ.1 ?_, hσ.2⟩
      rw [Pi.add_apply, h0, h1, add_zero]
    · exact Or.inl ⟨h0, hσ.2⟩
lemma lf_smul (a : ℝ) {c : Chain X n} (h : IsLocallyFinite c) : IsLocallyFinite (a • c) := fun K hK =>
  (h K hK).subset fun σ hσ => ⟨fun h0 => hσ.1 (by rw [Pi.smul_apply, h0, smul_zero]), hσ.2⟩
lemma lf_neg {c : Chain X n} (h : IsLocallyFinite c) : IsLocallyFinite (-c) := by
  have := lf_smul (-1) h; rwa [neg_one_smul] at this
lemma lf_sub {c c' : Chain X n} (h : IsLocallyFinite c) (h' : IsLocallyFinite c') : IsLocallyFinite (c - c') := by
  rw [sub_eq_add_neg]; exact lf_add h (lf_neg h')

lemma bdry_add {c c' : Chain X (n+1)} (h : IsLocallyFinite c) (h' : IsLocallyFinite c') : boundary (c + c') = boundary c + boundary c' := by
  funext τ
  have hK := cpt_range τ
  rw [Pi.add_apply, bdry_cut h hK (hit_range τ), bdry_cut h' hK (hit_range τ), ← Finsupp.add_apply, ← map_add, ← bdry_fin]
  refine bdry_loc fun σ i hi => ?_
  have : hit (Set.range τ) σ := hit_face (i := i) (hi ▸ hit_range τ)
  rw [Finsupp.add_apply, cut_hit h hK this, cut_hit h' hK this]; rfl

lemma bdry_smul (a : ℝ) {c : Chain X (n+1)} : boundary (a • c) = a • boundary c := by
  funext τ
  rw [Pi.smul_apply, boundary, boundary, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [tsum_mul_left]; ring
lemma bdry_neg {c : Chain X (n+1)} : boundary (-c) = -boundary c := by
  have := bdry_smul (-1) (c := c); rwa [neg_one_smul, neg_one_smul] at this
lemma bdry_sub {c c' : Chain X (n+1)} (h : IsLocallyFinite c) (h' : IsLocallyFinite c') : boundary (c - c') = boundary c - boundary c' := by
  rw [sub_eq_add_neg, bdry_add h (lf_neg h'), bdry_neg, ← sub_eq_add_neg]

section fam
variable {ι : Type} (c : ι → Chains X n)
/-- locally finite family of finite chains -/
def LF : Prop := ∀ K : Set X, IsCompact K → {j | ∃ σ, c j σ ≠ 0 ∧ hit K σ}.Finite

/-- its sum -/
def Sm' : Chain X n := fun σ => ∑ᶠ j, c j σ

variable {c}
lemma Sm_at {K : Set X} (F : Finset ι) (hF : ∀ j σ, c j σ ≠ 0 → hit K σ → j ∈ F) {σ : Simplex X n} (h : hit K σ) :
    Sm' c σ = (∑ j ∈ F, c j) σ := by
  rw [Finsupp.finset_sum_apply, Sm']
  exact finsum_eq_sum_of_support_subset _ fun j hj => hF j σ hj h

lemma Sm_lf (h : LF c) : IsLocallyFinite (Sm' c) := by
  intro K hK
  refine ((∑ j ∈ (h K hK).toFinset, c j).finite_support).subset fun σ hσ => ?_
  have := Sm_at (c := c) (K := K) (h K hK).toFinset (fun j σ h1 h2 => by rw [Set.Finite.mem_toFinset]; exact ⟨σ, h1, h2⟩) hσ.2
  exact fun h0 => hσ.1 (this.trans h0)
end fam

lemma Sm_bdry {ι : Type} {c : ι → Chains X (n+1)} {τ : Simplex X n} (F : Finset ι)
    (hF : ∀ j σ, c j σ ≠ 0 → hit (Set.range τ) σ → j ∈ F) : boundary (Sm' c) τ = bd X n (∑ j ∈ F, c j) τ := by
  rw [← bdry_fin]
  refine bdry_loc fun σ i hi => Sm_at F hF (hit_face (i := i) (hi ▸ hit_range τ))

end
end Tor
end

/-! ### Part: Esc -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- a cone region with its apex removed; `r` is the distance to the missing points, linear along the cone -/
structure Cone (X : Set E) where
  r : X → ℝ
  B : ℝ
  le : ∀ x, r x ≤ B
  cont : Continuous r
  cpt : ∀ ε > 0, IsCompact {x | ε ≤ r x}
  pos : ∀ x, 0 < r x
  N : Set X
  q : E
  mem : ∀ x ∈ N, ∀ l : ℝ, 0 < l → l ≤ 1 → ∃ h : q + l • ((x:E) - q) ∈ X, (⟨_, h⟩ : X) ∈ N ∧ r ⟨_, h⟩ = l * r x

namespace Cone
variable {X : Set E} (A : Cone X)

lemma cpt_pos {K : Set X} (hK : IsCompact K) : ∃ ε > 0, ∀ x ∈ K, ε ≤ A.r x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact hx.elim⟩
  · obtain ⟨x, _, hx⟩ := hK.exists_isMinOn h A.cont.continuousOn
    exact ⟨A.r x, A.pos x, fun y hy => hx hy⟩

def li (k : ℕ) (t : ℝ) : ℝ := (1/2)^k * (1 - t/2)
lemma li_pos (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < li k t := mul_pos (by positivity) (by linarith [ht.2])
lemma li_le (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : li k t ≤ (1/2)^k :=
  mul_le_of_le_one_right (by positivity) (by linarith [ht.1])
lemma li_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : li k t ≤ 1 :=
  (li_le k ht).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma pc (m : ℕ) : Continuous fun p : K2 m => (⟨p.val.1, p.2.1⟩ : Dl m) :=
  Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

open Classical in
/-- homotopy from the `k`-th to the next scaling -/
def hs (k : ℕ) (m : ℕ) (σ : Simplex X m) : C(K2 m, X) :=
  if h : ∀ x, σ x ∈ A.N then
    ⟨fun p => ⟨A.q + li k p.val.2 • ((σ ⟨p.val.1, p.2.1⟩ : E) - A.q), (A.mem _ (h _) _ (li_pos k p.2.2) (li_one k p.2.2)).1⟩, by
      have h2 : Continuous fun p : K2 m => p.val.2 := continuous_snd.comp continuous_subtype_val
      apply Continuous.subtype_mk
      refine continuous_const.add (Continuous.smul ?_ ((continuous_subtype_val.comp (σ.continuous.comp (pc m))).sub continuous_const))
      exact continuous_const.mul (continuous_const.sub (h2.div_const _))⟩
  else σ.comp ⟨_, pc m⟩

lemma hs_val {k m : ℕ} {σ : Simplex X m} (h : ∀ x, σ x ∈ A.N) (p : K2 m) :
    (A.hs k m σ p : E) = A.q + li k p.val.2 • ((σ ⟨p.val.1, p.2.1⟩ : E) - A.q) := by
  rw [hs, dif_pos h]; rfl

lemma hs_mem {k m : ℕ} {σ : Simplex X m} (h : ∀ x, σ x ∈ A.N) (p : K2 m) :
    A.hs k m σ p ∈ A.N ∧ A.r (A.hs k m σ p) = li k p.val.2 * A.r (σ ⟨p.val.1, p.2.1⟩) := by
  obtain ⟨h1, h2⟩ := A.mem _ (h ⟨p.val.1, p.2.1⟩) _ (li_pos k p.2.2) (li_one k p.2.2)
  rw [show A.hs k m σ p = ⟨_, h1⟩ from Subtype.ext (A.hs_val h p)]
  exact h2

lemma hs_face (k : ℕ) {m : ℕ} {σ : Simplex X (m+1)} (h : ∀ x, σ x ∈ A.N) (i : Fin (m+2)) :
    (A.hs k (m+1) σ).comp (fm i) = A.hs k m (face σ i) := by
  ext p : 1
  apply Subtype.ext
  rw [A.hs_val (σ := face σ i) (fun x => h _)]
  exact A.hs_val h _

/-- simplices in the cone -/
def inN {m : ℕ} (σ : Simplex X m) : Prop := ∀ x, σ x ∈ A.N

/-- `k`-th scaling -/
def sc (k m : ℕ) : Chains X m →ₗ[ℝ] Chains X m := lf fun σ => sg (nd0 (A.hs k m σ))

lemma nd01 (k : ℕ) {m : ℕ} {σ : Simplex X m} (h : A.inN σ) : nd1 (A.hs k m σ) = nd0 (A.hs (k+1) m σ) := by
  ext x : 1
  apply Subtype.ext
  refine (A.hs_val h _).trans ((A.hs_val h _).trans ?_).symm
  change A.q + li (k+1) 0 • ((σ x : E) - A.q) = A.q + li k 1 • ((σ x : E) - A.q)
  congr 2
  simp only [li]; ring

lemma hom_sc (k : ℕ) {m : ℕ} {c : Chains X (m+1)} (hc : c ∈ Su A.inN) :
    bd X (m+1) (Pr (A.hs k) (m+1) c) + Pr (A.hs k) m (bd X m c) = A.sc (k+1) (m+1) c - A.sc k (m+1) c := by
  refine Su_eq ((bd X (m+1)).comp (Pr (A.hs k) (m+1)) + (Pr (A.hs k) m).comp (bd X m)) (A.sc (k+1) (m+1) - A.sc k (m+1)) (fun σ hσ => ?_) hc
  change bd X (m+1) (Pr (A.hs k) (m+1) (sg σ)) + Pr (A.hs k) m (bd X m (sg σ)) = A.sc (k+1) (m+1) (sg σ) - A.sc k (m+1) (sg σ)
  rw [bd_Pr _ _ (A.hs_face k hσ), A.nd01 k hσ, sc, sc, lf_sg, lf_sg]

lemma sc_zero {m : ℕ} {c : Chains X m} (hc : c ∈ Su A.inN) : A.sc 0 m c = c := by
  refine Su_eq (A.sc 0 m) LinearMap.id (fun σ hσ => ?_) hc
  change A.sc 0 m (sg σ) = sg σ
  rw [sc, lf_sg]
  congr 1
  ext x : 1
  apply Subtype.ext
  refine (A.hs_val hσ _).trans ?_
  change A.q + li 0 0 • ((σ x : E) - A.q) = _
  simp [li]

/-- where the prism of a simplex can live -/
lemma Pr_sup (k : ℕ) {m : ℕ} {σ : Simplex X m} (h : A.inN σ) : Pr (A.hs k) m (sg σ) ∈
    Su (fun ρ : Simplex X (m+1) => A.inN ρ ∧ (∀ x, A.r (ρ x) ≤ (1/2)^k * A.B) ∧ ∀ ε, (∃ x, ε ≤ A.r (ρ x)) → ∃ x, ε ≤ A.r (σ x)) := by
  rw [Su_iff]
  intro ρ hρ
  have h1 : ∀ S : Set X, (∀ p, A.hs k m σ p ∈ S) → ∀ x, ρ x ∈ S := fun S hS x =>
    (Pr_In (A.hs k) (S := S) σ hS) (Finsupp.mem_support_iff.mpr hρ) x
  refine ⟨h1 _ fun p => (A.hs_mem h p).1, h1 {x | A.r x ≤ (1/2)^k * A.B} fun p => ?_, fun ε ⟨x, hx⟩ => ?_⟩
  · change A.r _ ≤ _
    rw [(A.hs_mem h p).2]
    exact mul_le_mul (li_le k p.2.2) (A.le _) (A.pos _).le (by positivity)
  · by_contra hn
    push Not at hn
    have h2 := h1 {x | A.r x < ε} (fun p => by
      change A.r _ < _
      rw [(A.hs_mem h p).2]
      exact (mul_le_of_le_one_left (A.pos _).le (li_one k p.2.2)).trans_lt (hn _)) x
    exact absurd hx (not_le.mpr h2)

lemma big_M (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ k ≥ M, (1/2:ℝ)^k * A.B < ε := by
  have : Tendsto (fun k : ℕ => (1/2:ℝ)^k * A.B) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const A.B
  exact eventually_atTop.mp (this.eventually (gt_mem_nhds hε))

/-- a locally finite cycle in the cone bounds: push it to the apex -/
theorem esc {m : ℕ} {v : Chain X (m+1)} (hv : IsLocallyFinite v) (hN : ∀ σ, v σ ≠ 0 → A.inN σ) (hb : boundary v = 0) :
    ∃ b : Chain X (m+2), IsLocallyFinite b ∧ (∀ σ, b σ ≠ 0 → A.inN σ) ∧ boundary b = v ∧
      ((∀ σ, ∃ z : ℤ, v σ = z) → ∀ σ, ∃ z : ℤ, b σ = z) := by
  classical
  let c : Simplex X (m+1) × ℕ → Chains X (m+2) := fun j => (-v j.1) • Pr (A.hs j.2) (m+1) (sg j.1)
  have hsup : ∀ j σ, c j σ ≠ 0 → v j.1 ≠ 0 ∧ A.inN σ ∧ (∀ x, A.r (σ x) ≤ (1/2)^j.2 * A.B) ∧ ∀ ε, (∃ x, ε ≤ A.r (σ x)) → ∃ x, ε ≤ A.r (j.1 x) := by
    intro j σ h
    have h1 : v j.1 ≠ 0 := fun h0 => h (by change ((-v j.1) • Pr (A.hs j.2) (m+1) (sg j.1)) σ = 0; rw [Finsupp.smul_apply, h0]; simp)
    have h2 : Pr (A.hs j.2) (m+1) (sg j.1) σ ≠ 0 := fun h0 => h (by change ((-v j.1) • Pr (A.hs j.2) (m+1) (sg j.1)) σ = 0; rw [Finsupp.smul_apply, h0]; simp)
    exact ⟨h1, Su_iff.mp (A.Pr_sup j.2 (hN _ h1)) σ h2⟩
  have hfin : ∀ ε, ∀ hε : 0 < ε, ∃ M : ℕ, (∀ k ≥ M, (1/2:ℝ)^k * A.B < ε) ∧ ∀ K : Set X, (∀ x ∈ K, ε ≤ A.r x) →
      ∀ j σ, c j σ ≠ 0 → hit K σ → j ∈ (hv _ (A.cpt ε hε)).toFinset ×ˢ Finset.range M := by
    intro ε hε
    obtain ⟨M, hM⟩ := A.big_M ε hε
    refine ⟨M, hM, fun K hK j σ hj ⟨t, ht⟩ => ?_⟩
    obtain ⟨h1, _, h3, h4⟩ := hsup j σ hj
    rw [Finset.mem_product, Set.Finite.mem_toFinset, Finset.mem_range]
    refine ⟨⟨h1, h4 ε ⟨t, hK _ ht⟩⟩, ?_⟩
    by_contra hk
    exact absurd ((hK _ ht).trans (h3 t)) (not_le.mpr (hM _ (not_lt.mp hk)))
  refine ⟨Sm' c, Sm_lf fun K hK => ?_, fun σ hσ => ?_, ?_, fun hZ σ => ?_⟩
  · obtain ⟨ε, hε, h⟩ := A.cpt_pos hK
    obtain ⟨M, _, hM⟩ := hfin ε hε
    exact (Finset.finite_toSet _).subset fun j ⟨σ, h1, h2⟩ => hM K h j σ h1 h2
  · obtain ⟨j, hj⟩ : ∃ j, c j σ ≠ 0 := by
      by_contra h; push Not at h
      exact hσ (by rw [Sm', finsum_congr h, finsum_zero])
    exact (hsup j σ hj).2.1
  · funext τ
    obtain ⟨ε, hε, h⟩ := A.cpt_pos (cpt_range τ)
    obtain ⟨M, hM', hM⟩ := hfin ε hε
    rw [Sm_bdry _ (hM _ h)]
    set w := cut hv (A.cpt ε hε) with hw
    have hwN : w ∈ Su A.inN := Su_iff.mpr fun σ hσ => hN σ (cut_ne hv _ hσ).2
    have hwsum : ∀ k, ∑ σ ∈ (hv _ (A.cpt ε hε)).toFinset, c (σ, k) = - Pr (A.hs k) (m+1) w := by
      intro k
      have h1 : w = ∑ σ ∈ (hv _ (A.cpt ε hε)).toFinset, v σ • sg σ := by
        ext ρ
        rw [Finsupp.finset_sum_apply]
        by_cases hρ : ρ ∈ (hv _ (A.cpt ε hε)).toFinset
        · rw [Finset.sum_eq_single ρ (fun σ _ hne => by rw [Finsupp.smul_apply, sg, Finsupp.single_eq_of_ne hne.symm, smul_zero])
            (fun h => absurd hρ h), Finsupp.smul_apply, sg, Finsupp.single_eq_same, smul_eq_mul, mul_one]
          rw [Set.Finite.mem_toFinset] at hρ
          exact cut_hit hv _ hρ.2
        · rw [Finset.sum_eq_zero fun σ hσ => by
            have hne : ρ ≠ σ := fun h => hρ (by rw [h]; exact hσ)
            rw [Finsupp.smul_apply, sg, Finsupp.single_eq_of_ne hne, smul_zero]]
          by_contra h0
          obtain ⟨h1, h2⟩ := cut_ne hv _ h0
          exact hρ (by rw [Set.Finite.mem_toFinset]; exact ⟨h2, h1⟩)
      rw [h1, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_smul, ← neg_smul]
    rw [Finset.sum_product_right]
    simp only [hwsum]
    rw [Finset.sum_neg_distrib, map_neg, map_sum]
    have h2 : ∀ k, bd X (m+1) (Pr (A.hs k) (m+1) w) = (A.sc (k+1) (m+1) w - A.sc k (m+1) w) - Pr (A.hs k) m (bd X m w) := fun k =>
      eq_sub_of_add_eq (A.hom_sc k hwN)
    simp only [h2]
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => A.sc k (m+1) w), A.sc_zero hwN]
    have hx0 : ε ≤ A.r (τ (Vt _ 0)) := h _ ⟨_, rfl⟩
    have h3 : A.sc M (m+1) w τ = 0 := by
      have : A.sc M (m+1) w ∈ Su (fun ρ : Simplex X (m+1) => ∀ x, A.r (ρ x) < ε) := by
        refine Su_le _ _ (fun σ hσ => ?_) hwN
        change A.sc M (m+1) (sg σ) ∈ _
        rw [sc, lf_sg]
        refine Su_single fun x => ?_
        refine lt_of_le_of_lt (le_of_eq (A.hs_mem hσ _).2) (lt_of_le_of_lt ?_ (hM' M le_rfl))
        exact mul_le_mul (li_le M ⟨le_rfl, zero_le_one⟩) (A.le _) (A.pos _).le (by positivity)
      by_contra h0
      exact absurd hx0 (not_le.mpr (Su_iff.mp this τ h0 _))
    have h4 : (∑ k ∈ Finset.range M, Pr (A.hs k) m (bd X m w)) τ = 0 := by
      rw [Finsupp.finset_sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz : bd X m w ∈ Su (fun ρ : Simplex X m => A.inN ρ ∧ ¬ hit {x | ε ≤ A.r x} ρ) := by
        refine Su_and ?_ (Su_iff.mpr fun ρ hρ hh => hρ ?_)
        · refine Su_le _ _ (fun σ hσ => ?_) hwN
          change bd X m (sg σ) ∈ _
          rw [bd_sg]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Su_single fun x => hσ _)
        · rw [hw, ← bdry_cut hv _ hh, hb]; rfl
      have : Pr (A.hs k) m (bd X m w) ∈ Su (fun ρ : Simplex X (m+1) => ¬ ∃ x, ε ≤ A.r (ρ x)) := by
        refine Su_le _ _ (fun σ hσ => ?_) hz
        refine Su_mono (fun ρ hρ hh => ?_) (A.Pr_sup k hσ.1)
        exact hσ.2 (hρ.2.2 ε hh)
      by_contra h0
      exact Su_iff.mp this τ h0 ⟨_, hx0⟩
    rw [Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.sub_apply, h3, h4, cut_hit hv _ ⟨_, hx0⟩]; ring
  · obtain ⟨ε, hε, h⟩ := A.cpt_pos (cpt_range σ)
    obtain ⟨M, _, hM⟩ := hfin ε hε
    rw [Sm_at _ (hM _ h) (hit_range σ)]
    refine AddSubgroup.sum_mem Zc (fun j _ => ?_) σ
    obtain ⟨z, hz⟩ := hZ j.1
    change (-v j.1) • _ ∈ _
    rw [hz, ← Int.cast_neg]
    exact Zc_smul _ (ZPr _ (Zc_single _))

end Cone
end
end Tor
end

/-! ### Part: Fnm -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section

section
variable {X : Type} [TopologicalSpace X] {n : ℕ}
lemma bd_bd' (c : Chains X (n+2)) : bd X n (bd X (n+1) c) = 0 := bd_bd c

lemma bdry_sup {c : Chain X (n+1)} {τ : Simplex X n} (h : boundary c τ ≠ 0) : ∃ σ i, face σ i = τ ∧ c σ ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  rw [bdry_loc (c' := 0) (fun σ i hi => hn σ i hi)]
  simp [boundary]

lemma bdry_lf {c : Chain X (n+1)} (hc : IsLocallyFinite c) : IsLocallyFinite (boundary c) := by
  intro K hK
  refine ((bd X n (cut hc hK)).finite_support).subset fun τ hτ => ?_
  have h : hit K τ := hτ.2
  exact fun h0 => hτ.1 ((bdry_cut hc hK h).trans h0)

lemma bdry_bdry {c : Chain X (n+2)} (hc : IsLocallyFinite c) : boundary (boundary c) = 0 := by
  funext τ
  have hK := cpt_range τ
  rw [show boundary (boundary c) τ = boundary (⇑(bd X (n+1) (cut hc hK))) τ from bdry_loc fun σ i hi => by
    exact bdry_cut hc hK (hit_face (i := i) (hi ▸ hit_range τ)), bdry_fin, bd_bd]
  rfl
end

namespace Cx
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V I K Q : Type} [LinearOrder V] {n : ℕ} (A : Cx E V I K Q n)
variable [Fintype I] [Finite K] [Finite V]

/-- correcting the relative fundamental chain in the ends gives a fundamental cycle -/
theorem fund (i₀ : I) {C : Set A.X} (hC : IsCompact C) (hout : ∀ {m : ℕ} (σ : Simplex A.X m), ¬ hit C σ → A.nn σ)
    (hnull : ∀ y : Chain A.X (n+1), IsLocallyFinite y → (∀ σ, y σ ≠ 0 → A.nn σ) → boundary y = 0 → IsBoundary y)
    {t : Chain A.X (n+1)} (ht : IsLocallyFinite t) (htn : ∀ σ, t σ ≠ 0 → A.nn σ) (htb : boundary t = bd A.X n A.u0)
    (htZ : ∀ σ, ∃ z : ℤ, t σ = z) : IsFundamental ((A.u0 : Simplex A.X (n+1) → ℝ) - t) := by
  have lu := fin_lf A.u0
  have hcyc : boundary ((A.u0 : Simplex A.X (n+1) → ℝ) - t) = 0 := by
    rw [bdry_sub lu ht, bdry_fin, htb, sub_self]
  have face_nn : ∀ {m : ℕ} {c : Chain A.X (m+1)}, (∀ σ, c σ ≠ 0 → A.nn σ) → ∀ τ, boundary c τ ≠ 0 → A.nn τ := by
    intro m c h τ hτ
    obtain ⟨σ, i, hi, hs⟩ := bdry_sup hτ
    rw [← hi]; exact A.nn_face (h σ hs) i
  have rest : ∀ {m : ℕ} {c : Chain A.X m} (hc : IsLocallyFinite c), ∀ σ, (c - ⇑(cut hc hC)) σ ≠ 0 → A.nn σ := by
    intro m c hc σ hσ
    apply hout
    intro hh
    apply hσ
    rw [Pi.sub_apply, cut_hit hc hC hh, sub_self]
  refine ⟨⟨lf_sub lu ht, hcyc, fun σ => ?_⟩, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := A.u0_Z σ
    obtain ⟨b, hb⟩ := htZ σ
    exact ⟨a - b, by rw [Pi.sub_apply, ha, hb]; push_cast; rfl⟩
  · rintro ⟨b, hb, he⟩
    have hb2 := rest hb
    set b1 := cut hb hC
    have h1 : boundary b = ⇑(bd A.X (n+1) b1) + boundary (b - ⇑b1) := by
      rw [← bdry_fin, ← bdry_add (fin_lf _) (lf_sub hb (fin_lf _))]; congr 1; abel
    have hf : A.u0 - bd A.X (n+1) b1 ∈ Su A.nn := by
      rw [Su_iff]
      intro τ hτ
      have h2 : (A.u0 - bd A.X (n+1) b1) τ = t τ + boundary (b - ⇑b1) τ := by
        have := congrFun (h1.symm.trans he) τ
        simp only [Pi.add_apply, Pi.sub_apply] at this
        rw [Finsupp.sub_apply]; linarith
      rw [h2] at hτ
      by_cases h3 : t τ = 0
      · rw [h3, zero_add] at hτ
        exact face_nn hb2 τ hτ
      · exact htn τ h3
    exact A.nbd i₀ b1 hf (by abel)
  · rintro w ⟨hw, hwb, hwZ⟩
    have hw2 := rest hw
    have hw1 : cut hw hC ∈ Zc := fun σ => by
      by_cases h : hit C σ
      · rw [cut_hit hw hC h]; exact hwZ σ
      · exact ⟨0, by rw [cut_not hw hC h]; simp⟩
    set w1 := cut hw hC
    have h1 : bd A.X n w1 ∈ Su A.nn := by
      rw [Su_iff]
      intro τ hτ
      refine face_nn hw2 τ fun h0 => hτ ?_
      have := congrFun (bdry_sub hw (fin_lf w1)) τ
      rw [h0, hwb, bdry_fin, Pi.sub_apply, Pi.zero_apply, zero_sub] at this
      linarith
    obtain ⟨k, b, f, hf, h2, hZ⟩ := A.rel h1
    obtain ⟨z, rfl⟩ := hZ hw1
    refine ⟨z, ?_⟩
    have lz := lf_smul (z:ℝ) (lf_sub lu ht)
    have l1 : IsLocallyFinite (w - (z:ℝ) • ((A.u0 : Simplex A.X (n+1) → ℝ) - t) - ⇑(bd A.X (n+1) b)) := lf_sub (lf_sub hw lz) (fin_lf _)
    obtain ⟨b', hb', he'⟩ := hnull _ l1 (fun σ hσ => by
      by_cases h3 : (w - ⇑w1) σ = 0
      · by_cases h4 : t σ = 0
        · by_cases h5 : f σ = 0
          · exfalso
            apply hσ
            have h6 := DFunLike.congr_fun h2 σ
            simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h5] at h6
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h4] at h3 ⊢
            linarith
          · exact Su_iff.mp hf σ h5
        · exact htn σ h4
      · exact hw2 σ h3) (by
      rw [bdry_sub (lf_sub hw lz) (fin_lf _), bdry_sub hw lz, hwb, bdry_smul, hcyc, bdry_fin, bd_bd]; simp)
    refine ⟨b' + ⇑b, lf_add hb' (fin_lf _), ?_⟩
    rw [bdry_add hb' (fin_lf _), he', bdry_fin]; abel

end Cx
end
end Tor
end

/-! ### Part: Cov -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section

/-- the universal cover of a torus end, with depth coordinate -/
abbrev P3 := ↥(Set.univ : Set (ℝ × ℝ × ℝ))
def pt (h a b : ℝ) : P3 := ⟨(a, b, h), trivial⟩
def T1 (x : P3) : P3 := pt x.1.2.2 (x.1.1 + 4) x.1.2.1
def T2' (x : P3) : P3 := pt x.1.2.2 x.1.1 (x.1.2.1 + 4)
def swp (x : P3) : P3 := pt x.1.2.2 x.1.2.1 x.1.1
def lev (x : P3) : P3 := pt (x.1.2.2 + 1) x.1.1 x.1.2.1
def dbA (x : P3) : P3 := pt (x.1.2.2 + 1) (2 * x.1.1) (2 * x.1.2.1)

/-- boundaries, up to translations by the period lattice -/
def Bz (m : ℕ) : Submodule ℝ (T P3 m) :=
  LinearMap.range (d m) ⊔ (LinearMap.range (mp T1 - LinearMap.id) ⊔ LinearMap.range (mp T2' - LinearMap.id))

lemma Bz_d {m} (c : T P3 (m+1)) : d m c ∈ Bz m := Submodule.mem_sup_left ⟨c, rfl⟩
lemma Bz_1 {m} (c : T P3 m) : mp T1 c - c ∈ Bz m := Submodule.mem_sup_right (Submodule.mem_sup_left ⟨c, rfl⟩)
lemma Bz_2 {m} (c : T P3 m) : mp T2' c - c ∈ Bz m := Submodule.mem_sup_right (Submodule.mem_sup_right ⟨c, rfl⟩)

lemma Bz_le {m} {M : Submodule ℝ (T P3 m)} (h0 : ∀ c, d m c ∈ M) (h1 : ∀ c, mp T1 c - c ∈ M) (h2 : ∀ c, mp T2' c - c ∈ M) : Bz m ≤ M := by
  refine sup_le ?_ (sup_le ?_ ?_)
  · rintro _ ⟨c, rfl⟩; exact h0 c
  · rintro _ ⟨c, rfl⟩; exact h1 c
  · rintro _ ⟨c, rfl⟩; exact h2 c

/-- product of a chain in the first variable with a chain of edges in the second -/
def Xr (h : ℝ) {m : ℕ} (c : T ℝ m) : T ℝ 2 →ₗ[ℝ] T P3 (m+1) := lft fun v => pr (fun a => pt h a (v 0)) (fun a => pt h a (v 1)) m c
def Yr (h : ℝ) {m : ℕ} (c : T ℝ m) : T ℝ 1 →ₗ[ℝ] T P3 m := lft fun v => mp (fun a => pt h a (v 0)) c

lemma Xr_e (h : ℝ) {m : ℕ} (c : T ℝ m) (v : Fin 2 → ℝ) : Xr h c (e v) = pr (fun a => pt h a (v 0)) (fun a => pt h a (v 1)) m c := by rw [Xr, lft_e]

lemma Xr_sub (h : ℝ) {m : ℕ} (c c' : T ℝ m) (μ) : Xr h (c - c') μ = Xr h c μ - Xr h c' μ := by
  have : Xr h (c - c') = Xr h c - Xr h c' := by
    apply ext_e; intro v; rw [LinearMap.sub_apply, Xr_e, Xr_e, Xr_e, map_sub]
  rw [this]; rfl
lemma Xr_add (h : ℝ) {m : ℕ} (c c' : T ℝ m) (μ) : Xr h (c + c') μ = Xr h c μ + Xr h c' μ := by
  have : Xr h (c + c') = Xr h c + Xr h c' := by
    apply ext_e; intro v; rw [LinearMap.add_apply, Xr_e, Xr_e, Xr_e, map_add]
  rw [this]; rfl

lemma d_Xr (h : ℝ) {m : ℕ} (c : T ℝ (m+1)) (μ : T ℝ 2) : d (m+1) (Xr h c μ) + Xr h (d m c) μ = Yr h c (d 1 μ) := by
  have : (d (m+1)).comp (Xr h c) + Xr h (d m c) = (Yr h c).comp (d 1) := by
    apply ext_e; intro v
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, Xr_e, Xr_e, d_pr, d_e, map_sum, Fin.sum_univ_two]
    simp only [map_smul, Yr, lft_e]
    simp [sub_eq_add_neg]
  exact congrArg (fun f => f μ) this

def s4 (a : ℝ) : ℝ := a + 4
def db (a : ℝ) : ℝ := 2 * a

lemma Xr_T1 (h : ℝ) {m : ℕ} (c : T ℝ m) (μ) : Xr h (mp s4 c) μ = mp T1 (Xr h c μ) := by
  have : Xr h (mp s4 c) = (mp T1).comp (Xr h c) := by
    apply ext_e; intro v
    rw [LinearMap.comp_apply, Xr_e, Xr_e]
    exact (pr_mp _ _ _ _ s4 T1 (fun _ => rfl) (fun _ => rfl) _ _).symm
  rw [this]; rfl
lemma Yr_T2 (h : ℝ) {m : ℕ} (c : T ℝ m) (x) : Yr h c (mp s4 x) = mp T2' (Yr h c x) := by
  have : (Yr h c).comp (mp s4) = (mp T2').comp (Yr h c) := by
    apply ext_e; intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mp_e, Yr, lft_e, lft_e, mp_mp]; rfl
  exact congrArg (fun f => f x) this

/-- edge chains that close up modulo the period -/
def per (μ : T ℝ 2) : Prop := ∃ x : T ℝ 1, d 1 μ = mp s4 x - x

lemma Xr_bd (h : ℝ) {m : ℕ} (c : T ℝ (m+1)) {μ : T ℝ 2} (hμ : per μ) : Xr h (d m c) μ ∈ Bz (m+1) := by
  obtain ⟨x, hx⟩ := hμ
  rw [eq_sub_of_add_eq' (d_Xr h c μ), hx, map_sub, Yr_T2]
  exact Submodule.sub_mem _ (Bz_2 _) (Bz_d _)

def lam : T ℝ 2 := e ![0,1] - e ![2,1] + e ![2,3] - e ![4,3]
def l04 : T ℝ 2 := e ![0,4]

lemma d2 (a b : ℝ) : d 1 (e ![a,b]) = e ![b] - e ![a] := by
  rw [d_e, Fin.sum_univ_two, sub_eq_add_neg]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]; congr 1
  · simp only [Fin.val_one, pow_one, neg_one_smul]; congr 2; funext i; fin_cases i; rfl

lemma mp2 (f : ℝ → ℝ) (a b : ℝ) : mp f (e ![a,b]) = e ![f a, f b] := by
  rw [mp_e]; congr 1; funext i; fin_cases i <;> rfl
lemma mp1 (f : ℝ → ℝ) (a : ℝ) : mp f (e ![a]) = e ![f a] := by
  rw [mp_e]; congr 1; funext i; fin_cases i; rfl

lemma exact1 (c c' : T ℝ 2) (h : d 1 c = d 1 c') : ∃ w, c - c' = d 2 w :=
  ⟨cone 0 (c - c'), by rw [d_cone, map_sub, h, sub_self, map_zero, sub_zero]⟩

lemma d_lam : d 1 lam = e ![4] - e ![0] := by simp only [lam, map_add, map_sub, d2]; abel

lemma dbl_lam : mp db lam = e ![0,2] - e ![4,2] + e ![4,6] - e ![8,6] := by
  simp only [lam, map_add, map_sub, mp2, db]; norm_num

lemma per_lam : per lam := ⟨e ![0], by rw [d_lam, mp1, s4, zero_add]⟩
lemma per_db : per (mp db lam) := ⟨e ![0] + e ![4], by
  rw [dbl_lam]; simp only [map_add, map_sub, d2, mp1, s4]; norm_num; abel⟩

lemma dbl1 (h : ℝ) {μ : T ℝ 2} (hμ : per μ) : Xr h (mp db lam) μ - (2:ℝ) • Xr h lam μ ∈ Bz 3 := by
  obtain ⟨w, hw⟩ := exact1 (mp db lam) (l04 + mp s4 l04) (by
    rw [dbl_lam, l04, mp2]; simp only [map_add, map_sub, d2, s4]; norm_num)
  obtain ⟨w', hw'⟩ := exact1 lam l04 (by rw [d_lam, l04, d2])
  have h1 := Xr_bd h w hμ
  have h2 := Xr_bd h w' hμ
  rw [← hw, Xr_sub, Xr_add, Xr_T1] at h1
  rw [← hw', Xr_sub] at h2
  have h3 := Bz_1 (Xr h l04 μ)
  have := Submodule.sub_mem _ (Submodule.add_mem _ h1 h3) (Submodule.smul_mem _ (2:ℝ) h2)
  convert this using 1
  rw [smul_sub, two_smul, two_smul]; abel

lemma cons1 {α : Type} (a : α) (v : Fin 0 → α) : (Fin.cons a v : Fin 1 → α) = ![a] := by funext i; fin_cases i; rfl

lemma Xr_swap (h : ℝ) (c μ : T ℝ 2) : Xr h c μ = - mp swp (Xr h μ c) := by
  have key : ∀ v w : Fin 2 → ℝ, Xr h (e v) (e w) = - mp swp (Xr h (e w) (e v)) := by
    intro v w
    have hp : ∀ (f g : ℝ → P3) (v : Fin 2 → ℝ), pr f g 2 (e v) = e ![f (v 0), g (v 0), g (v 1)] - e ![f (v 0), f (v 1), g (v 1)] := by
      intro f g v
      have h1 : pr f g 1 (e (Fin.tail v)) = e ![f (v 1), g (v 1)] := by
        rw [pr, lft_e, pr, LinearMap.zero_apply, map_zero, sub_zero]
        congr 1; funext i; fin_cases i <;> rfl
      rw [pr, lft_e, h1, cone_e]
      congr 2 <;> · funext i; fin_cases i <;> rfl
    rw [Xr_e, Xr_e, hp, hp, map_sub, mp_e, mp_e, neg_sub]
    congr 2 <;> · funext i; fin_cases i <;> rfl
  have h1 : ∀ v, Xr h (e v) = - (mp swp).comp ((lft fun w => Xr h (e w) (e v))) := by
    intro v; apply ext_e; intro w
    rw [key, LinearMap.neg_apply, LinearMap.comp_apply, lft_e]
  have h2 : ∀ v (μ : T ℝ 2), (lft fun w => Xr h (e w) (e v)) μ = Xr h μ (e v) := by
    intro v μ
    have : (lft fun w : Fin 2 → ℝ => Xr h (e w) (e v)) = pr (fun a => pt h a (v 0)) (fun a => pt h a (v 1)) 2 := by
      apply ext_e; intro w; rw [lft_e, Xr_e]
    rw [this, Xr_e]
  have h3 : ∀ v, Xr h (e v) μ = - mp swp (Xr h μ (e v)) := fun v => by rw [h1, LinearMap.neg_apply, LinearMap.comp_apply, h2]
  have h4 : ∀ c, (lft fun v : Fin 2 → ℝ => Xr h (e v) μ) c = Xr h c μ := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]; have := Xr_sub h (0 : T ℝ 2) 0 μ; rw [sub_self, sub_self] at this; exact this.symm
    | add c c' h h' => rw [map_add, h, h', Xr_add]
    | single v a =>
      have hs : ∀ (a : ℝ) (c : T ℝ 2) μ, Xr h (a • c) μ = a • Xr h c μ := by
        intro a c μ
        have : Xr h (a • c) = a • Xr h c := by apply ext_e; intro v; rw [LinearMap.smul_apply, Xr_e, Xr_e, map_smul]
        rw [this]; rfl
      have : Finsupp.single v a = a • (e v : T ℝ 2) := by rw [e, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul, lft_e, hs]
  have h5 : (lft fun v : Fin 2 → ℝ => Xr h (e v) μ) = - (mp swp).comp (Xr h μ) := by
    apply ext_e; intro v; rw [lft_e, h3]; rfl
  rw [← h4, h5]; rfl

lemma Bz_mp {m} (f : P3 → P3) (h1 : ∃ j : ℕ, ∃ k : ℕ, ∀ x, f (T1 x) = (T1^[j]) ((T2'^[k]) (f x)))
    (h2 : ∃ j : ℕ, ∃ k : ℕ, ∀ x, f (T2' x) = (T1^[j]) ((T2'^[k]) (f x))) {c : T P3 m} (hc : c ∈ Bz m) : mp f c ∈ Bz m := by
  have it1 : ∀ (j : ℕ) (c : T P3 m), mp (T1^[j]) c - c ∈ Bz m := by
    intro j
    induction j with
    | zero => intro c; rw [Function.iterate_zero]; have : mp (id : P3 → P3) c = c := by
                have : mp (n := m) (id : P3 → P3) = LinearMap.id := by apply ext_e; intro v; rw [mp_e]; rfl
                rw [this]; rfl
              rw [this, sub_self]; exact Submodule.zero_mem _
    | succ j ih =>
      intro c
      rw [Function.iterate_succ, ← mp_mp]
      have := Submodule.add_mem _ (ih (mp T1 c)) (Bz_1 c)
      rwa [sub_add_sub_cancel] at this
  have it2 : ∀ (j : ℕ) (c : T P3 m), mp (T2'^[j]) c - c ∈ Bz m := by
    intro j
    induction j with
    | zero => intro c; rw [Function.iterate_zero]; have : mp (id : P3 → P3) c = c := by
                have : mp (n := m) (id : P3 → P3) = LinearMap.id := by apply ext_e; intro v; rw [mp_e]; rfl
                rw [this]; rfl
              rw [this, sub_self]; exact Submodule.zero_mem _
    | succ j ih =>
      intro c
      rw [Function.iterate_succ, ← mp_mp]
      have := Submodule.add_mem _ (ih (mp T2' c)) (Bz_2 c)
      rwa [sub_add_sub_cancel] at this
  have gen : ∀ g : P3 → P3, (∃ j : ℕ, ∃ k : ℕ, ∀ x, f (g x) = (T1^[j]) ((T2'^[k]) (f x))) → ∀ c : T P3 m, mp f (mp g c - c) ∈ Bz m := by
    rintro g ⟨j, k, h⟩ c
    have : mp f (mp g c) = mp (T1^[j]) (mp (T2'^[k]) (mp f c)) := by
      rw [mp_mp, mp_mp, mp_mp]; congr 1; congr 1; funext x; exact h x
    rw [map_sub, this]
    have := Submodule.add_mem _ (it1 j (mp (T2'^[k]) (mp f c))) (it2 k (mp f c))
    rwa [sub_add_sub_cancel] at this
  refine (Bz_le (M := (Bz m).comap (mp f)) (fun c => ?_) (gen T1 h1) (gen T2' h2)) hc
  rw [Submodule.mem_comap, mp_d]; exact Bz_d _

def bet : T P3 3 := Xr 0 lam lam

lemma swp_Bz {m} {c : T P3 m} (hc : c ∈ Bz m) : mp swp c ∈ Bz m :=
  Bz_mp swp ⟨0, 1, fun _ => rfl⟩ ⟨1, 0, fun _ => rfl⟩ hc

lemma dbA_Bz {m} {c : T P3 m} (hc : c ∈ Bz m) : mp dbA c ∈ Bz m := by
  refine Bz_mp dbA ⟨2, 0, fun x => ?_⟩ ⟨0, 2, fun x => ?_⟩ hc
  · apply Subtype.ext; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, dbA, T1, pt]; ext <;> simp; ring
  · apply Subtype.ext; simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, dbA, T2', pt]; ext <;> simp; ring

lemma Xr_db (h : ℝ) {m : ℕ} (c : T ℝ m) (μ) : mp dbA (Xr h c μ) = Xr (h+1) (mp db c) (mp db μ) := by
  have : (mp dbA).comp (Xr h c) = (Xr (h+1) (mp db c)).comp (mp db) := by
    apply ext_e; intro v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Xr_e, mp_e, Xr_e]
    exact pr_mp _ _ _ _ db dbA (fun _ => rfl) (fun _ => rfl) _ _
  exact congrArg (fun f => f μ) this

lemma Xr_lev (h : ℝ) {m : ℕ} (c : T ℝ m) (μ) : mp lev (Xr h c μ) = Xr (h+1) c μ := by
  have hid : mp (id : ℝ → ℝ) c = c := by
    have : mp (n := m) (id : ℝ → ℝ) = LinearMap.id := by apply ext_e; intro v; rw [mp_e]; rfl
    rw [this]; rfl
  have : (mp lev).comp (Xr h c) = Xr (h+1) c := by
    apply ext_e; intro v
    rw [LinearMap.comp_apply, Xr_e, Xr_e]
    have := pr_mp (fun a => pt h a (v 0)) (fun a => pt h a (v 1)) (fun a => pt (h+1) a (v 0)) (fun a => pt (h+1) a (v 1)) id lev (fun _ => rfl) (fun _ => rfl) m c
    rwa [hid] at this
  exact congrArg (fun f => f μ) this

lemma d_bet : ∃ x y : T P3 2, d 2 bet = (mp T1 x - x) + (mp T2' y - y) := by
  refine ⟨- Xr 0 (e ![0]) lam, Yr 0 lam (e ![0]), ?_⟩
  have h1 := eq_sub_of_add_eq (d_Xr 0 lam lam)
  have h2 : d 1 lam = mp s4 (e ![0]) - e ![0] := by rw [d_lam, mp1, s4]; norm_num
  rw [bet, h1, h2, map_sub, Yr_T2, Xr_sub, Xr_T1, map_neg]; abel

/-- doubling multiplies the torus class by four -/
theorem quad : (1/4:ℝ) • mp dbA bet - bet ∈ Bz 3 := by
  have h1 : Xr 1 (mp db lam) (mp db lam) - (4:ℝ) • Xr 1 lam lam ∈ Bz 3 := by
    have a1 := dbl1 1 per_db
    have a2 := swp_Bz (dbl1 1 per_lam)
    rw [map_sub, map_smul, show mp swp (Xr 1 (mp db lam) lam) = - Xr 1 lam (mp db lam) by rw [Xr_swap 1 lam (mp db lam), neg_neg],
      show mp swp (Xr 1 lam lam) = - Xr 1 lam lam by conv_rhs => rw [Xr_swap 1 lam lam, neg_neg]] at a2
    have := Submodule.sub_mem _ a1 (Submodule.smul_mem _ (2:ℝ) a2)
    convert this using 1
    simp only [smul_sub, smul_neg, smul_smul]; norm_num; abel
  have h2 : Xr 1 lam lam - bet ∈ Bz 3 := by
    have a1 := d_pr (id : P3 → P3) lev 2 bet
    have hid : mp (id : P3 → P3) bet = bet := by
      have : mp (n := 3) (id : P3 → P3) = LinearMap.id := by apply ext_e; intro v; rw [mp_e]; rfl
      rw [this]; rfl
    obtain ⟨x, y, hxy⟩ := d_bet
    have t1 : ∀ x : T P3 2, pr id lev 2 (mp T1 x) = mp T1 (pr id lev 2 x) := fun x =>
      (pr_mp id lev id lev T1 T1 (fun _ => rfl) (fun _ => rfl) 2 x).symm
    have t2 : ∀ x : T P3 2, pr id lev 2 (mp T2' x) = mp T2' (pr id lev 2 x) := fun x =>
      (pr_mp id lev id lev T2' T2' (fun _ => rfl) (fun _ => rfl) 2 x).symm
    have e0 : mp lev bet = Xr 1 lam lam := by rw [bet, Xr_lev]; norm_num
    rw [hid, e0, hxy, map_add, map_sub, map_sub, t1, t2] at a1
    rw [← a1]
    exact Submodule.add_mem _ (Bz_d _) (Submodule.add_mem _ (Bz_1 _) (Bz_2 _))
  have h3 : mp dbA bet = Xr 1 (mp db lam) (mp db lam) := by rw [bet, Xr_db]; norm_num
  rw [h3]
  have := Submodule.add_mem _ (Submodule.smul_mem _ (1/4:ℝ) h1) h2
  convert this using 1
  rw [smul_sub, smul_smul]; norm_num

end
end Tor
end

/-! ### Part: Csp -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
variable {X : Type} [TopologicalSpace X]

/-- realize tuple chains on the cover and push them down -/
def Pp (p : C(P3, X)) (k m : ℕ) : T P3 (m+1) →ₗ[ℝ] Chains X m := ((push p).comp (re Cx.cu)).comp ((mp dbA^[k]))

lemma Pp_d (p : C(P3, X)) (k m : ℕ) (c : T P3 (m+2)) : Pp p k m (d (m+1) c) = bd X m (Pp p k (m+1) c) := by
  rw [Pp, Pp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, mp_d, re_d, push_bd]

lemma Pp_succ (p : C(P3, X)) (k m : ℕ) (c : T P3 (m+1)) : Pp p k m (mp dbA c) = Pp p (k+1) m c := by
  rw [Pp, Pp, LinearMap.comp_apply, LinearMap.comp_apply, mp_mp]; rfl

lemma dbA_it (k : ℕ) (x : P3) : dbA^[k] x = pt (x.1.2.2 + k) (2^k * x.1.1) (2^k * x.1.2.1) := by
  induction k with
  | zero => simp [pt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    apply Subtype.ext
    simp only [dbA, pt]
    ext <;> push_cast <;> ring

lemma Pp_per (p : C(P3, X)) (hp1 : ∀ x, p (T1 x) = p x) (hp2 : ∀ x, p (T2' x) = p x) (k m : ℕ) (c : T P3 (m+1)) :
    Pp p k m (mp T1 c) = Pp p k m c ∧ Pp p k m (mp T2' c) = Pp p k m c := by
  have i1 : ∀ (j : ℕ) x, p (pt x.1.2.2 (x.1.1 + 4 * j) x.1.2.1) = p x := by
    intro j
    induction j with
    | zero => intro x; simp [pt]
    | succ j ih =>
      intro x
      rw [← ih x, ← hp1 (pt x.1.2.2 (x.1.1 + 4 * j) x.1.2.1)]
      congr 1; apply Subtype.ext; simp only [T1, pt]; ext <;> push_cast <;> ring
  have i2 : ∀ (j : ℕ) x, p (pt x.1.2.2 x.1.1 (x.1.2.1 + 4 * j)) = p x := by
    intro j
    induction j with
    | zero => intro x; simp [pt]
    | succ j ih =>
      intro x
      rw [← ih x, ← hp2 (pt x.1.2.2 x.1.1 (x.1.2.1 + 4 * j))]
      congr 1; apply Subtype.ext; simp only [T2', pt]; ext <;> push_cast <;> ring
  have sumv : ∀ (w : Fin (m+1) → P3) (x : Dl m), (R Cx.cu w x : ℝ × ℝ × ℝ) =
      (∑ i, x.val i * (w i).1.1, ∑ i, x.val i * (w i).1.2.1, ∑ i, x.val i * (w i).1.2.2) := by
    intro w x
    rw [R_val]
    ext
    · simp [Prod.fst_sum]
    · simp [Prod.fst_sum, Prod.snd_sum]
    · simp [Prod.snd_sum]
  have hs : ∀ x : Dl m, ∑ i, x.val i = 1 := fun x => x.2.2
  constructor
  · have : (Pp p k m).comp (mp T1) = Pp p k m := by
      apply ext_e; intro v
      rw [LinearMap.comp_apply, mp_e, Pp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        mp_e, mp_e, re_e, re_e, push_sg, push_sg]
      congr 1; ext x : 1
      change p _ = p _
      rw [← i1 (2^k) (R Cx.cu (dbA^[k] ∘ v) x)]
      congr 1; apply Subtype.ext
      rw [sumv, pt, sumv]
      simp only [Function.comp, dbA_it, T1, pt]
      ext
      · push_cast
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_mul, hs]; ring
      · rfl
      · rfl
    exact congrArg (fun f => f c) this
  · have : (Pp p k m).comp (mp T2') = Pp p k m := by
      apply ext_e; intro v
      rw [LinearMap.comp_apply, mp_e, Pp, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        mp_e, mp_e, re_e, re_e, push_sg, push_sg]
      congr 1; ext x : 1
      change p _ = p _
      rw [← i2 (2^k) (R Cx.cu (dbA^[k] ∘ v) x)]
      congr 1; apply Subtype.ext
      rw [sumv, pt, sumv]
      simp only [Function.comp, dbA_it, T2', pt]
      ext
      · rfl
      · push_cast
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [← Finset.sum_mul, hs]; ring
      · rfl
    exact congrArg (fun f => f c) this

def l1 {ι : Type} (c : ι →₀ ℝ) : ℝ := ∑ x ∈ c.support, |c x|

lemma l1_sum {ι : Type} (c : ι →₀ ℝ) (S : Finset ι) (h : c.support ⊆ S) : ∑ x ∈ S, |c x| = l1 c :=
  (Finset.sum_subset h fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx, abs_zero]).symm

lemma l1_add {ι : Type} [DecidableEq ι] (a b : ι →₀ ℝ) : l1 (a + b) ≤ l1 a + l1 b := by
  rw [← l1_sum (a+b) (a.support ∪ b.support) Finsupp.support_add, ← l1_sum a (a.support ∪ b.support) Finset.subset_union_left,
    ← l1_sum b (a.support ∪ b.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_add_le _ _

lemma l1_smul {ι : Type} (a : ℝ) (b : ι →₀ ℝ) : l1 (a • b) = |a| * l1 b := by
  rw [← l1_sum (a • b) b.support Finsupp.support_smul, l1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]

lemma l1_Pp (p : C(P3, X)) (k m : ℕ) (c : T P3 (m+1)) : l1 (Pp p k m c) ≤ l1 c := by
  classical
  have key : ∀ S : Finset (Fin (m+1) → P3), ∀ a : (Fin (m+1) → P3) → ℝ, l1 (Pp p k m (∑ v ∈ S, a v • e v)) ≤ ∑ v ∈ S, |a v| := by
    intro S a
    induction S using Finset.induction_on with
    | empty => simp [l1]
    | insert v S hv ih =>
      rw [Finset.sum_insert hv, Finset.sum_insert hv, map_add, map_smul]
      refine (l1_add _ _).trans (add_le_add ?_ ih)
      rw [l1_smul, Pp, LinearMap.comp_apply, LinearMap.comp_apply, mp_e, re_e, push_sg]
      have : l1 (sg (p.comp (R Cx.cu (dbA^[k] ∘ v)))) = 1 := by
        rw [l1, sg, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton, Finsupp.single_eq_same, abs_one]
      rw [this, mul_one]
  have h1 : c = ∑ v ∈ c.support, c v • e v := by
    conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    exact Finset.sum_congr rfl fun v _ => by rw [e, Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [h1]
  exact key _ _

/-- depth of pushed chains -/
lemma Pp_deep (p : C(P3, X)) (r : X → ℝ) (hr : ∀ x, r (p x) ≤ 2 * Real.exp (- x.1.2.2)) (N : Set X) (hN : ∀ x, p x ∈ N) (m : ℕ) (c : T P3 (m+1)) :
    ∃ H : ℝ, ∀ k : ℕ, Pp p k m c ∈ Su (fun σ : Simplex X m => (∀ x, σ x ∈ N) ∧ ∀ x, r (σ x) ≤ 2 * Real.exp (H - k)) := by
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ v ∈ c.support, ∀ i, - H ≤ (v i).1.2.2 := by
    obtain ⟨B, hB⟩ := (((c.support ×ˢ (Finset.univ : Finset (Fin (m+1)))).image fun x => -(x.1 x.2).1.2.2)).bddAbove
    exact ⟨B, fun v hv i => by
      have := hB (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(v, i), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩))
      simp only at this; linarith⟩
  refine ⟨H, fun k => ?_⟩
  have hc : c ∈ Su (fun v : Fin (m+1) → P3 => ∀ i, - H ≤ (v i).1.2.2) := Su_iff.mpr fun v hv => hH v (Finsupp.mem_support_iff.mpr hv)
  refine Su_le _ _ (fun v hv => ?_) hc
  change Pp p k m (e v) ∈ _
  rw [Pp, LinearMap.comp_apply, LinearMap.comp_apply, mp_e, re_e, push_sg]
  refine Su_single ⟨fun x => hN _, fun x => (hr _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  have h1 : (R Cx.cu (dbA^[k] ∘ v) x : ℝ × ℝ × ℝ).2.2 = ∑ i, x.val i * ((v i).1.2.2 + k) := by
    rw [R_val]; simp [Prod.snd_sum, dbA_it, pt]
  rw [h1]
  have h2 : (∑ i, x.val i * (k - H)) ≤ ∑ i, x.val i * ((v i).1.2.2 + k) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith [hv i]) (x.2.1 i)
  rw [← Finset.sum_mul, x.2.2, one_mul] at h2
  linarith

lemma exp_small (H ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ k ≥ M, 2 * Real.exp (H - (k:ℕ)) < ε := by
  have h1 : Tendsto (fun k : ℕ => 2 * Real.exp (H - k)) atTop (nhds (2 * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_atBot_add_const_left atTop H (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) |>.congr fun k => by
      simp [sub_eq_add_neg]
  rw [mul_zero] at h1
  exact eventually_atTop.mp (h1.eventually (gt_mem_nhds hε))

/-- a summable chain in a torus end with the torus class as its boundary -/
theorem cusp (p : C(P3, X)) (hp1 : ∀ x, p (T1 x) = p x) (hp2 : ∀ x, p (T2' x) = p x)
    (r : X → ℝ) (hr : ∀ x, r (p x) ≤ 2 * Real.exp (- x.1.2.2)) (hK : ∀ K : Set X, IsCompact K → ∃ ε > 0, ∀ x ∈ K, ε ≤ r x)
    (N : Set X) (hN : ∀ x, p x ∈ N) :
    ∃ t : Chain X 3, IsLocallyFinite t ∧ (∀ σ, t σ ≠ 0 → ∀ x, σ x ∈ N) ∧ boundary t = ⇑(Pp p 0 2 bet) ∧ Summable fun σ => |t σ| := by
  classical
  have hq := quad
  rw [Bz, Submodule.mem_sup] at hq
  obtain ⟨_, ⟨W, rfl⟩, y, hy, hq⟩ := hq
  rw [Submodule.mem_sup] at hy
  obtain ⟨_, ⟨y1, rfl⟩, _, ⟨y2, rfl⟩, rfl⟩ := hy
  have hW : ∀ k, bd X 2 (Pp p k 3 W) = (1/4:ℝ) • Pp p (k+1) 2 bet - Pp p k 2 bet := by
    intro k
    have := congrArg (Pp p k 2) hq
    simp only [map_add, map_sub, map_smul, LinearMap.sub_apply, LinearMap.id_apply, (Pp_per p hp1 hp2 k 2 _).1, (Pp_per p hp1 hp2 k 2 _).2, Pp_succ,
      sub_self, add_zero, Pp_d] at this
    exact this
  let c : ℕ → Chains X 3 := fun k => (-(1/4:ℝ)^k) • Pp p k 3 W
  obtain ⟨H, hH⟩ := Pp_deep p r hr N hN 3 W
  obtain ⟨H', hH'⟩ := Pp_deep p r hr N hN 2 bet
  have hsup : ∀ k σ, c k σ ≠ 0 → (∀ x, σ x ∈ N) ∧ ∀ x, r (σ x) ≤ 2 * Real.exp (H - k) := by
    intro k σ h
    refine Su_iff.mp (hH k) σ fun h0 => h ?_
    change ((-(1/4:ℝ)^k) • Pp p k 3 W) σ = 0
    rw [Finsupp.smul_apply, h0, smul_zero]
  have hfin : ∀ K : Set X, IsCompact K → ∃ M : ℕ, ∀ k σ, c k σ ≠ 0 → hit K σ → k < M := by
    intro K hKc
    obtain ⟨ε, hε, h⟩ := hK K hKc
    obtain ⟨M, hM⟩ := exp_small H ε hε
    refine ⟨M, fun k σ hk ⟨x, hx⟩ => ?_⟩
    by_contra hh
    exact absurd ((h _ hx).trans ((hsup k σ hk).2 x)) (not_le.mpr (hM k (not_lt.mp hh)))
  refine ⟨Sm' c, Sm_lf fun K hKc => ?_, fun σ hσ => ?_, ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hfin K hKc
    exact (Set.finite_lt_nat M).subset fun k ⟨σ, h1, h2⟩ => hM k σ h1 h2
  · obtain ⟨k, hk⟩ : ∃ k, c k σ ≠ 0 := by
      by_contra h; push Not at h
      exact hσ (by rw [Sm', finsum_congr h, finsum_zero])
    exact (hsup k σ hk).1
  · funext τ
    obtain ⟨M, hM⟩ := hfin _ (cpt_range τ)
    obtain ⟨ε, hε, h⟩ := hK _ (cpt_range τ)
    obtain ⟨M', hM'⟩ := exp_small H' ε hε
    rw [Sm_bdry (Finset.range (max M M')) (fun k σ h1 h2 => Finset.mem_range.mpr ((hM k σ h1 h2).trans_le (le_max_left _ _)))]
    have h1 : ∀ k, bd X 2 (c k) = -((1/4:ℝ)^(k+1) • Pp p (k+1) 2 bet - (1/4:ℝ)^k • Pp p k 2 bet) := by
      intro k
      change bd X 2 ((-(1/4:ℝ)^k) • Pp p k 3 W) = _
      rw [map_smul, hW, smul_sub, smul_smul, pow_succ, neg_smul, neg_mul, neg_smul]; abel
    rw [map_sum, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_neg_distrib,
      Finset.sum_range_sub (fun k => (1/4:ℝ)^k • Pp p k 2 bet)]
    have h2 : Pp p (max M M') 2 bet τ = 0 := by
      by_contra h0
      have := (Su_iff.mp (hH' _) τ h0).2 (Vt 2 0)
      exact absurd ((h _ ⟨_, rfl⟩).trans this) (not_le.mpr (hM' _ (le_max_right _ _)))
    rw [Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.smul_apply, h2]; simp
  · have hn : ∀ k, l1 (c k) ≤ (1/4:ℝ)^k * l1 W := by
      intro k
      change l1 ((-(1/4:ℝ)^k) • Pp p k 3 W) ≤ _
      rw [l1_smul, abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (l1_Pp p k 3 W) (by positivity)
    have hs : ∀ k, HasSum (fun σ => |c k σ|) (l1 (c k)) := fun k => by
      refine hasSum_sum_of_ne_finset_zero fun σ hσ => ?_
      rw [Finsupp.notMem_support_iff.mp hσ, abs_zero]
    have h1 : Summable fun x : ℕ × Simplex X 3 => |c x.1 x.2| := by
      refine (summable_prod_of_nonneg fun x => abs_nonneg _).mpr ⟨fun k => (hs k).summable, ?_⟩
      refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun σ => abs_nonneg _) (fun k => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).mul_right (l1 W))
      rw [(hs k).tsum_eq]; exact hn k
    have h2 : Summable fun x : Simplex X 3 × ℕ => c x.2 x.1 := (summable_abs_iff.mp h1).prod_symm
    have h3 := h2.prod
    have h4 : ∀ σ, Sm' c σ = ∑' k, c k σ := by
      intro σ
      obtain ⟨M, hM⟩ := hfin _ (cpt_range σ)
      exact (tsum_eq_finsum ((Set.finite_lt_nat M).subset fun k hk => hM k σ hk (hit_range σ))).symm
    simp only [h4]
    exact h3.abs

end
end Tor
end

/-! ### Part: Tab -/
section
/-! Tables: the boundary of a cuboctahedron cut into 20 triangles, and 16 copies of the cone over it. -/
namespace Tor
namespace Y

/-- the three roots `e_i - e_j` of each triangle -/
def ch : Fin 20 → Fin 3 → Fin 4 × Fin 4 := ![![(0,1), (0,2), (0,3)], ![(1,0), (1,2), (1,3)], ![(2,0), (2,1), (2,3)], ![(3,0), (3,1), (3,2)], ![(0,2), (0,3), (1,3)], ![(0,2), (1,2), (1,3)], ![(0,1), (0,3), (2,3)], ![(0,1), (2,1), (2,3)], ![(0,1), (0,2), (3,2)], ![(0,1), (3,1), (3,2)], ![(1,0), (1,3), (2,3)], ![(1,0), (2,0), (2,3)], ![(1,0), (1,2), (3,2)], ![(1,0), (3,0), (3,2)], ![(2,0), (2,1), (3,1)], ![(2,0), (3,0), (3,1)], ![(0,3), (1,3), (2,3)], ![(0,2), (1,2), (3,2)], ![(0,1), (2,1), (3,1)], ![(1,0), (2,0), (3,0)]]
/-- signs of the first coordinates -/
def chi : Fin 20 → Fin 4 → ℤ := ![![1, -1, -1, -1], ![-1, 1, -1, -1], ![-1, -1, 1, -1], ![-1, -1, -1, 1], ![1, 1, -1, -1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, 1], ![-1, 1, 1, -1], ![-1, 1, 1, -1], ![-1, 1, -1, 1], ![-1, 1, -1, 1], ![-1, -1, 1, 1], ![-1, -1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, 1, 1], ![-1, 1, 1, 1]]
def p1 : Fin 20 → Fin 4 := ![0, 1, 2, 3, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 0, 0, 0, 1]
def n1 : Fin 20 → Fin 4 := ![1, 0, 0, 0, 2, 2, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 3, 2, 1, 0]
/-- which half of a square -/
def hf : Fin 20 → ℤ := ![0, 0, 0, 0, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0, 0, 0, 0]
def sgt : Fin 20 → ℤ := ![1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1]
def par : Fin 20 → Fin 20 := ![0, 5, 7, 9, 0, 4, 0, 6, 0, 8, 16, 10, 17, 3, 2, 3, 4, 8, 7, 11]

/-- neighbour across an edge -/
def ptn : Fin 20 → Fin 3 → Fin 20 × Fin 3 := ![![(4,2), (6,2), (8,2)], ![(5,0), (10,2), (12,2)], ![(7,0), (11,0), (14,2)], ![(9,0), (13,0), (15,0)], ![(16,2), (5,1), (0,0)], ![(1,0), (4,1), (17,2)], ![(16,1), (7,1), (0,1)], ![(2,0), (6,1), (18,2)], ![(17,1), (9,1), (0,2)], ![(3,0), (8,1), (18,1)], ![(16,0), (11,1), (1,1)], ![(2,1), (10,1), (19,2)], ![(17,0), (13,1), (1,2)], ![(3,1), (12,1), (19,1)], ![(18,0), (15,1), (2,2)], ![(3,2), (14,1), (19,0)], ![(10,0), (6,0), (4,0)], ![(12,0), (8,0), (5,2)], ![(14,0), (9,2), (7,2)], ![(15,2), (13,2), (11,2)]]
/-- code of the vertex over a root -/
def vc (ep : Fin 16) (x : Fin 4 × Fin 4) : Fin 256 :=
  Fin.ofNat 256 (64 * x.1.val + 16 * x.2.val + (ep.val - (if ep.val.testBit x.1.val then 2^x.1.val else 0) - (if ep.val.testBit x.2.val then 2^x.2.val else 0)))
def bb (a : Fin 16) (k : Fin 4) : Bool := a.val.testBit k.val
def tv (i : Fin 16 × Fin 20) : Fin 4 → Fin 256 := Fin.cons (Fin.ofNat 256 i.1.val) (fun l => vc i.1 (ch i.2 l))
def E (ep : Fin 16) (i : Fin 4) : ℤ := if ep.val.testBit i.val then -1 else 1
def bt (v : Fin 256) (i : Fin 4) : ℤ := if v.val.testBit i.val then -1 else 1
def vi (v : Fin 256) : ℕ := v.val / 64
def vj (v : Fin 256) : ℕ := v.val / 16 % 4
/-- coordinates of the vertices -/
def pa (v : Fin 256) (i : Fin 4) : ℤ := if vi v = vj v then 0 else if i.val = vi v then 1 else if i.val = vj v then -1 else 0
def pb (v : Fin 256) (i : Fin 4) : ℤ := if vi v ≠ vj v ∧ (i.val = vi v ∨ i.val = vj v) then 0 else bt v i
def sgn (i : Fin 16 × Fin 20) : ℤ := E i.1 0 * E i.1 1 * E i.1 2 * E i.1 3 * sgt i.2
def sq (u : Fin 12) : Fin 20 := ⟨u.val + 4, by omega⟩
def qt (q : Fin 6) : Fin 20 := ⟨2 * q.val + 4, by omega⟩
def qu (u : Fin 12) : Fin 6 := ⟨u.val / 2, by omega⟩

lemma vc_ij : ∀ ep x, vi (vc ep x) = x.1.val ∧ vj (vc ep x) = x.2.val := by decide +kernel
lemma vc_inj {ep ep' : Fin 16} {x y : Fin 4 × Fin 4} (h : vc ep x = vc ep' y) : x = y := by
  have h1 := vc_ij ep x; have h2 := vc_ij ep' y
  rw [h] at h1
  exact Prod.ext (Fin.ext (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2))
lemma ch_ne : ∀ t l, (ch t l).1 ≠ (ch t l).2 := by decide +kernel
lemma z_ij : ∀ ep : Fin 16, vi (Fin.ofNat 256 ep.val) = vj (Fin.ofNat 256 ep.val) := by decide +kernel
lemma z_inj : ∀ ep ep' : Fin 16, Fin.ofNat 256 ep.val = Fin.ofNat 256 ep'.val → ep = ep' := by decide +kernel
lemma z_ne (ep ep' : Fin 16) (t : Fin 20) (l : Fin 3) : Fin.ofNat 256 ep.val ≠ tv (ep', t) l.succ := by
  intro h
  have h1 := z_ij ep
  rw [h] at h1
  have h2 := vc_ij ep' (ch t l)
  exact ch_ne t l (Fin.ext (h2.1.symm.trans (h1.trans h2.2)))
lemma ch_inj : ∀ t t', (∀ l, ch t l = ch t' l) → t = t' := by decide +kernel
lemma tv_mono' : ∀ ep t, Fin.ofNat 256 ep.val < vc ep (ch t 0) ∧ vc ep (ch t 0) < vc ep (ch t 1) ∧ vc ep (ch t 1) < vc ep (ch t 2) := by decide +kernel
lemma tv_mono (i) : StrictMono (tv i) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro l
  obtain ⟨h1, h2, h3⟩ := tv_mono' i.1 i.2
  fin_cases l
  · exact h1
  · exact h2
  · exact h3
lemma tv_zero : ∀ (ep : Fin 16) (t : Fin 20), tv (ep, t) 0 = Fin.ofNat 256 ep.val := fun _ _ => rfl

/-- coordinates of a root -/
def rt (x : Fin 4 × Fin 4) (k : Fin 4) : ℤ := if k = x.1 then 1 else if k = x.2 then -1 else 0
lemma pa_vc : ∀ ep, ∀ x : Fin 4 × Fin 4, x.1 ≠ x.2 → ∀ k, pa (vc ep x) k = rt x k := by decide +kernel
lemma pb_vc : ∀ ep, ∀ x : Fin 4 × Fin 4, x.1 ≠ x.2 → ∀ k, pb (vc ep x) k = if k = x.1 ∨ k = x.2 then 0 else E ep k := by decide +kernel
lemma O_a : ∀ ep : Fin 16, ∀ k, pa (Fin.ofNat 256 ep.val) k = 0 := by decide +kernel
lemma O_b : ∀ ep : Fin 16, ∀ k, pb (Fin.ofNat 256 ep.val) k = E ep k := by decide +kernel
lemma r_chi : ∀ t l k, 0 ≤ chi t k * rt (ch t l) k := by decide +kernel
lemma r_sum : ∀ x : Fin 4 × Fin 4, x.1 ≠ x.2 → rt x 0 + rt x 1 + rt x 2 + rt x 3 = 0 := by decide +kernel
lemma r_two : ∀ t l, chi t 0 * rt (ch t l) 0 + chi t 1 * rt (ch t l) 1 + chi t 2 * rt (ch t l) 2 + chi t 3 * rt (ch t l) 3 = 2 := by decide +kernel
lemma r_hf : ∀ t l, 0 ≤ hf t * (rt (ch t l) (p1 t) + rt (ch t l) (n1 t)) := by decide +kernel

lemma chi_sq : ∀ t k, chi t k = 1 ∨ chi t k = -1 := by decide +kernel
lemma E_sq : ∀ ep k, E ep k = 1 ∨ E ep k = -1 := by decide +kernel
lemma bb_ex (s : Fin 4 → Bool) : ∃ a, ∀ k, bb a k = s k := by
  have : ∀ x y z w : Bool, ∃ a, bb a 0 = x ∧ bb a 1 = y ∧ bb a 2 = z ∧ bb a 3 = w := by decide +kernel
  obtain ⟨a, h0, h1, h2, h3⟩ := this (s 0) (s 1) (s 2) (s 3)
  exact ⟨a, fun k => by fin_cases k <;> assumption⟩
lemma E_ex (s : Fin 4 → Bool) : ∃ ep, ∀ k, E ep k = if s k then 1 else -1 := by
  obtain ⟨a, ha⟩ := bb_ex fun k => !s k
  refine ⟨a, fun k => ?_⟩
  have := ha k
  rw [bb] at this
  rw [E, this]; cases s k <;> rfl
lemma E_inj : ∀ ep ep', (∀ k, E ep k = E ep' k) → ep = ep' := by decide +kernel
lemma hf_sq : ∀ u, (∀ k, chi (sq u) k = chi (qt (qu u)) k) ∧ p1 (sq u) = p1 (qt (qu u)) ∧ n1 (sq u) = n1 (qt (qu u)) := by decide +kernel
lemma hf_ex : ∀ q, ∀ s : Bool, ∃ u, qu u = q ∧ hf (sq u) = if s then 1 else -1 := by decide +kernel
lemma pat' : ∀ a : Fin 16, (∃ i, bb a i = true) → (∃ i, bb a i = false) → ∃ t0 t1, (∀ k, chi t0 k = if bb a k then 1 else -1) ∧
    (∀ k, chi t1 k = if bb a k then 1 else -1) ∧ p1 t0 = p1 t1 ∧ n1 t0 = n1 t1 ∧ (hf t0 = 0 ∨ hf t0 = 1) ∧ (hf t1 = 0 ∨ hf t1 = -1) := by decide +kernel
/-- every sign pattern occurs -/
lemma pat (s : Fin 4 → Bool) (h1 : ∃ i, s i = true) (h2 : ∃ i, s i = false) : ∃ t0 t1, (∀ k, chi t0 k = if s k then 1 else -1) ∧
    (∀ k, chi t1 k = if s k then 1 else -1) ∧ p1 t0 = p1 t1 ∧ n1 t0 = n1 t1 ∧ (hf t0 = 0 ∨ hf t0 = 1) ∧ (hf t1 = 0 ∨ hf t1 = -1) := by
  obtain ⟨a, ha⟩ := bb_ex s
  have := pat' a (by simpa only [ha] using h1) (by simpa only [ha] using h2)
  simpa only [ha] using this
lemma pat2 : ∀ t, chi t 0 + chi t 1 + chi t 2 + chi t 3 = 0 → ∃ q, ∀ k, chi t k = chi (qt q) k := by decide +kernel
lemma qt_sum : ∀ q, chi (qt q) 0 + chi (qt q) 1 + chi (qt q) 2 + chi (qt q) 3 = 0 := by decide +kernel
lemma qt_inj : ∀ q q', (∀ k, chi (qt q) k = chi (qt q') k) → q = q' := by decide +kernel

/-- first index in a bit set -/
def mn (a : Fin 16) : Fin 4 := if bb a 0 then 0 else if bb a 1 then 1 else if bb a 2 then 2 else 3
lemma mn_mem : ∀ a : Fin 16, (∃ k, bb a k = true) → bb a (mn a) = true := by decide +kernel
def St1 (t : Fin 20) (a b : Fin 16) : Prop := (∃ k, bb a k = true) ∧ (∃ k, bb b k = true) ∧ (∀ k, bb a k = true → chi t k = 1) ∧
    (∀ k, bb b k = true → chi t k = -1)
def St2 (t : Fin 20) (a b : Fin 16) : Prop := (hf t = 1 → bb b (n1 t) = true → bb a (p1 t) = true) ∧ (hf t = -1 → bb a (p1 t) = true → bb b (n1 t) = true)
instance (t a b) : Decidable (St1 t a b) := by unfold St1; infer_instance
instance (t a b) : Decidable (St2 t a b) := by unfold St2; infer_instance
/-- the first positive and the first negative index give a vertex of the triangle -/
lemma stair : ∀ t a b, St1 t a b → St2 t a b → ∃ l, ch t l = (mn a, mn b) := by decide +kernel
lemma mask : ∀ ep ep' (x : Fin 4 × Fin 4), x.1 ≠ x.2 → (∀ k, k ≠ x.1 → k ≠ x.2 → E ep k = E ep' k) → vc ep x = vc ep' x := by decide +kernel

/-- faces -/
def Fa (i : Fin 16 × Fin 20) (k : Fin 4) : Fin 3 → Fin 256 := tv i ∘ k.succAbove
def isq (t : Fin 20) : Bool := 4 ≤ t.val && t.val < 16
lemma isq_ex : ∀ t, isq t = true → ∃ u, sq u = t := by decide +kernel
def fl (t : Fin 20) (ep : Fin 16) : Fin 16 := Fin.ofNat 16 (ep.val ^^^ 2^(if t.val < 4 then t.val else 19 - t.val))
lemma fc0 : ∀ ep t, isq t = false → (∀ l, vc (fl t ep) (ch t l) = vc ep (ch t l)) ∧ fl t ep ≠ ep ∧ sgn (ep, t) + sgn (fl t ep, t) = 0 := by decide +kernel
lemma cov : ∀ t k, isq t = true ∨ k ≠ (if t.val < 4 then Fin.ofNat 4 t.val else Fin.ofNat 4 (19 - t.val)) → ∃ l, k ≠ (ch t l).1 ∧ k ≠ (ch t l).2 := by decide +kernel
lemma flu : ∀ t, isq t = false → ∀ ep ep', (∀ k, k ≠ (if t.val < 4 then Fin.ofNat 4 t.val else Fin.ofNat 4 (19 - t.val)) → E ep' k = E ep k) → ep' = ep ∨ ep' = fl t ep := by decide +kernel
lemma vc_E {ep ep' : Fin 16} {x : Fin 4 × Fin 4} (hx : x.1 ≠ x.2) (h : vc ep' x = vc ep x) (k) (h1 : k ≠ x.1) (h2 : k ≠ x.2) : E ep' k = E ep k := by
  have a1 := pb_vc ep' x hx k
  have a2 := pb_vc ep x hx k
  rw [if_neg (by tauto)] at a1 a2
  rw [← a1, ← a2, h]
lemma fc0u (t ep ep') (h : ∀ l, vc ep' (ch t l) = vc ep (ch t l)) : ep' = ep ∨ (isq t = false ∧ ep' = fl t ep) := by
  cases ht : isq t
  · refine (flu t ht ep ep' fun k hk => ?_).imp id fun h => ⟨rfl, h⟩
    obtain ⟨l, h1, h2⟩ := cov t k (Or.inr hk)
    exact vc_E (ch_ne t l) (h l) k h1 h2
  · refine Or.inl (E_inj _ _ fun k => ?_)
    obtain ⟨l, h1, h2⟩ := cov t k (Or.inl ht)
    exact vc_E (ch_ne t l) (h l) k h1 h2
lemma fc1 : ∀ t (k : Fin 3), ptn t k ≠ (t, k) ∧ (∀ l, ch (ptn t k).1 ((ptn t k).2.succAbove l) = ch t (k.succAbove l)) ∧
    sgt t * (-1)^(k.val+1) + sgt (ptn t k).1 * (-1)^((ptn t k).2.val+1) = 0 := by decide +kernel
lemma fc1u : ∀ t (k : Fin 3), ∀ t' k', (∀ l, ch t' (k'.succAbove l) = ch t (k.succAbove l)) → (t', k') = (t, k) ∨ (t', k') = ptn t k := by decide +kernel
lemma nsq : ∀ t, isq t = false → ∀ q, ∃ l : Fin 3, chi (qt q) (ch t l).1 = -1 ∨ chi (qt q) (ch t l).2 = 1 := by decide +kernel
lemma par_adj : ∀ t, t = 0 ∨ ∃ k k' : Fin 3, ∀ l, ch (par t) (k'.succAbove l) = ch t (k.succAbove l) := by decide +kernel
lemma par_it : ∀ t, par (par (par (par (par t)))) = 0 := by decide +kernel
lemma fl_all : ∀ ep : Fin 16, ∃ x y z w : Bool, ep = (fun e => if x then fl 0 e else e) ((fun e => if y then fl 1 e else e)
    ((fun e => if z then fl 2 e else e) ((fun e => if w then fl 3 e else e) 0))) := by decide +kernel
lemma isq4 : isq 0 = false ∧ isq 1 = false ∧ isq 2 = false ∧ isq 3 = false := by decide
end Y
end Tor
end

/-! ### Part: Geo -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Y

/-- four points of the plane -/
abbrev E8 := Fin 4 → ℝ × ℝ

def XX : Set E8 := {x | (∀ i, |(x i).1| + |(x i).2| = 1) ∧ (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 = 0 ∧ ∃ i, (x i).2 ≠ 0}

/-- sign conditions of a cell -/
def Sg (ep : Fin 16) (t : Fin 20) (x : E8) : Prop := ∀ i, 0 ≤ (E ep i : ℝ) * (x i).2 ∧ 0 ≤ (chi t i : ℝ) * (x i).1
def S1 (t : Fin 20) (x : E8) : ℝ := chi t 0 * (x 0).1 + chi t 1 * (x 1).1 + chi t 2 * (x 2).1 + chi t 3 * (x 3).1
def Hf (t : Fin 20) (x : E8) : Prop := 0 ≤ (hf t : ℝ) * ((x (p1 t)).1 + (x (n1 t)).1)

abbrev KK := (Fin 16 × Fin 20) ⊕ (Fin 16 × Fin 12)
def CC : KK → Set E8
  | .inl i => {x | x ∈ XX ∧ Sg i.1 i.2 x ∧ S1 i.2 x ≤ 2 ∧ Hf i.2 x}
  | .inr j => {x | x ∈ XX ∧ Sg j.1 (sq j.2) x ∧ 2 ≤ S1 (sq j.2) x ∧ Hf (sq j.2) x}
def WW : KK → Set (Fin 256)
  | .inl i => Set.range (tv i)
  | .inr j => Set.range (fun l : Fin 3 => tv (j.1, sq j.2) l.succ)
def NN (q : Fin 6) : Set E8 := {x | x ∈ XX ∧ (∀ i, 0 ≤ (chi (qt q) i : ℝ) * (x i).1) ∧ 2 ≤ S1 (qt q) x}
def pp (v : Fin 256) : E8 := fun i => ((pa v i : ℝ), (pb v i : ℝ))

lemma chi_abs {t : Fin 20} {i : Fin 4} {a : ℝ} (h : 0 ≤ (chi t i : ℝ) * a) : |a| = chi t i * a := by
  rcases chi_sq t i with h' | h' <;> rw [h'] at h ⊢ <;> push_cast at h ⊢
  · rw [one_mul] at h ⊢; exact abs_of_nonneg h
  · rw [abs_of_nonpos (by linarith)]; ring
lemma E_abs {t : Fin 16} {i : Fin 4} {a : ℝ} (h : 0 ≤ (E t i : ℝ) * a) : |a| = E t i * a := by
  rcases E_sq t i with h' | h' <;> rw [h'] at h ⊢ <;> push_cast at h ⊢
  · rw [one_mul] at h ⊢; exact abs_of_nonneg h
  · rw [abs_of_nonpos (by linarith)]; ring

def G (x : E8) : ℝ := |(x 0).1| + |(x 1).1| + |(x 2).1| + |(x 3).1|

lemma S1_G {t : Fin 20} {x : E8} (h : ∀ i, 0 ≤ (chi t i : ℝ) * (x i).1) : S1 t x = G x := by
  rw [S1, G, chi_abs (h 0), chi_abs (h 1), chi_abs (h 2), chi_abs (h 3)]

lemma XX_lin {ep : Fin 16} {t : Fin 20} {x : E8} (h : Sg ep t x) : x ∈ XX ↔
    (∀ i, (chi t i : ℝ) * (x i).1 + E ep i * (x i).2 = 1) ∧ (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 = 0 ∧
      0 < (E ep 0 : ℝ) * (x 0).2 + E ep 1 * (x 1).2 + E ep 2 * (x 2).2 + E ep 3 * (x 3).2 := by
  have h1 : ∀ i, |(x i).1| + |(x i).2| = (chi t i : ℝ) * (x i).1 + E ep i * (x i).2 := fun i => by
    rw [chi_abs (h i).2, E_abs (h i).1]
  have h2 : (∃ i, (x i).2 ≠ 0) ↔ 0 < (E ep 0 : ℝ) * (x 0).2 + E ep 1 * (x 1).2 + E ep 2 * (x 2).2 + E ep 3 * (x 3).2 := by
    constructor
    · rintro ⟨i, hi⟩
      have h3 : 0 < (E ep i : ℝ) * (x i).2 := by rw [← E_abs (h i).1]; exact abs_pos.mpr hi
      have a0 := (h 0).1; have a1 := (h 1).1; have a2 := (h 2).1; have a3 := (h 3).1
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h3 <;> linarith
    · intro hp
      by_contra hn
      push Not at hn
      rw [hn 0, hn 1, hn 2, hn 3] at hp; simp at hp
  simp only [XX, Set.mem_setOf_eq, h1, h2]

lemma conv_aux (ep : Fin 16) (t : Fin 20) (P : ℝ → Prop) (hP : Convex ℝ {s | P s}) :
    Convex ℝ {x : E8 | x ∈ XX ∧ Sg ep t x ∧ P (S1 t x) ∧ Hf t x} := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hy
  have c1 : ∀ i, ((a • x + b • y) i).1 = a * (x i).1 + b * (y i).1 := fun i => rfl
  have c2 : ∀ i, ((a • x + b • y) i).2 = a * (x i).2 + b * (y i).2 := fun i => rfl
  have hs : Sg ep t (a • x + b • y) := fun i => by
    rw [c1, c2]
    constructor
    · have := add_nonneg (mul_nonneg ha (hx2 i).1) (mul_nonneg hb (hy2 i).1); linarith
    · have := add_nonneg (mul_nonneg ha (hx2 i).2) (mul_nonneg hb (hy2 i).2); linarith
  have hS : S1 t (a • x + b • y) = a • S1 t x + b • S1 t y := by simp only [S1, c1, smul_eq_mul]; ring
  refine ⟨(XX_lin hs).mpr ?_, hs, ?_, ?_⟩
  · obtain ⟨u1, u2, u3⟩ := (XX_lin hx2).mp hx1
    obtain ⟨w1, w2, w3⟩ := (XX_lin hy2).mp hy1
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [c1, c2]; linear_combination a * u1 i + b * w1 i + hab
    · simp only [c1]; linear_combination a * u2 + b * w2
    · simp only [c2]
      rcases ha.eq_or_lt with h | h
      · have hb1 : b = 1 := by linarith
        rw [← h, hb1]; linarith
      · have := add_pos_of_pos_of_nonneg (mul_pos h u3) (mul_nonneg hb w3.le)
        linarith
  · rw [hS]; exact hP hx3 hy3 ha hb hab
  · rw [Hf, c1, c1]; rw [Hf] at hx4 hy4
    have := add_nonneg (mul_nonneg ha hx4) (mul_nonneg hb hy4); linarith

lemma CC_conv (k : KK) : Convex ℝ (CC k) := by
  rcases k with i | j
  · exact conv_aux i.1 i.2 (fun s => s ≤ 2) (convex_Iic 2)
  · exact conv_aux j.1 (sq j.2) (fun s => 2 ≤ s) (convex_Ici 2)

lemma CC_sub (k : KK) : CC k ⊆ XX := by rcases k with i | j <;> exact fun x hx => hx.1

lemma cont1 (i : Fin 4) : Continuous fun x : XX => ((x : E8) i).1 := continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)
lemma cont2 (i : Fin 4) : Continuous fun x : XX => ((x : E8) i).2 := continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val)
lemma contS (t : Fin 20) : Continuous fun x : XX => S1 t x :=
  (((continuous_const.mul (cont1 0)).add (continuous_const.mul (cont1 1))).add (continuous_const.mul (cont1 2))).add (continuous_const.mul (cont1 3))
lemma clSg (ep t) : IsClosed {x : XX | Sg ep t x} := by
  simp only [Sg, Set.setOf_forall]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_le continuous_const (continuous_const.mul (cont2 i))).inter (isClosed_le continuous_const (continuous_const.mul (cont1 i)))
lemma clHf (t) : IsClosed {x : XX | Hf t x} := isClosed_le continuous_const (continuous_const.mul ((cont1 _).add (cont1 _)))

lemma CC_closed (k : KK) : IsClosed ((↑) ⁻¹' CC k : Set XX) := by
  rcases k with i | j
  · have : ((↑) ⁻¹' CC (.inl i) : Set XX) = {x : XX | Sg i.1 i.2 x} ∩ ({x : XX | S1 i.2 x ≤ 2} ∩ {x : XX | Hf i.2 x}) := by
      ext x; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    rw [this]; exact (clSg _ _).inter ((isClosed_le (contS _) continuous_const).inter (clHf _))
  · have : ((↑) ⁻¹' CC (.inr j) : Set XX) = {x : XX | Sg j.1 (sq j.2) x} ∩ ({x : XX | 2 ≤ S1 (sq j.2) x} ∩ {x : XX | Hf (sq j.2) x}) := by
      ext x; exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
    rw [this]; exact (clSg _ _).inter ((isClosed_le continuous_const (contS _)).inter (clHf _))

lemma XX_le {x : E8} (hx : x ∈ XX) (i : Fin 4) : |(x i).1| ≤ 1 := by have := hx.1 i; linarith [abs_nonneg (x i).2]

lemma G_lt {x : E8} (hx : x ∈ XX) : G x < 4 := by
  obtain ⟨i, hi⟩ := hx.2.2
  have h1 : |(x i).1| < 1 := by have := hx.1 i; linarith [abs_pos.mpr hi]
  have a0 := XX_le hx 0; have a1 := XX_le hx 1; have a2 := XX_le hx 2; have a3 := XX_le hx 3
  rw [G]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 <;> linarith

lemma two_le {x : E8} (hx : x ∈ XX) {i j : Fin 4} (hij : i ≠ j) : 2 * ((x i).1 + (x j).1) ≤ G x ∧ 2 * (-(x i).1 - (x j).1) ≤ G x := by
  have h := hx.2.1
  have b0 := abs_le.mp (le_refl |(x 0).1|); have b1 := abs_le.mp (le_refl |(x 1).1|)
  have b2 := abs_le.mp (le_refl |(x 2).1|); have b3 := abs_le.mp (le_refl |(x 3).1|)
  rw [G]
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; constructor <;> linarith)

lemma one_le' {x : E8} (hx : x ∈ XX) (i : Fin 4) : 2 * |(x i).1| ≤ G x := by
  have h := hx.2.1
  have b0 := abs_le.mp (le_refl |(x 0).1|); have b1 := abs_le.mp (le_refl |(x 1).1|)
  have b2 := abs_le.mp (le_refl |(x 2).1|); have b3 := abs_le.mp (le_refl |(x 3).1|)
  rw [G]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> [rcases abs_cases (x 0).1 with c | c; rcases abs_cases (x 1).1 with c | c; rcases abs_cases (x 2).1 with c | c; rcases abs_cases (x 3).1 with c | c] <;> linarith

lemma exE (x : E8) : ∃ ep, ∀ i, 0 ≤ (E ep i : ℝ) * (x i).2 ∧ ((x i).2 ≠ 0 → 0 < (E ep i : ℝ) * (x i).2) := by
  classical
  obtain ⟨ep, h⟩ := E_ex fun i => decide (0 ≤ (x i).2)
  refine ⟨ep, fun i => ?_⟩
  rw [h i]
  by_cases h0 : 0 ≤ (x i).2
  · simp only [h0, decide_true, if_true]; push_cast; rw [one_mul]; exact ⟨h0, fun h => lt_of_le_of_ne h0 h.symm⟩
  · simp only [h0, decide_false]; push_cast
    push Not at h0
    constructor
    · push_cast; linarith
    · intro _; push_cast; linarith

lemma NN_ends (q : Fin 6) (x : E8) (hx : x ∈ NN q) : ∃ k, x ∈ CC k ∧ CC k ⊆ NN q := by
  obtain ⟨hX, hc, h2⟩ := hx
  obtain ⟨ep, hep⟩ := exE x
  obtain ⟨u, hu, hh⟩ := hf_ex q (decide (0 ≤ (x (p1 (qt q))).1 + (x (n1 (qt q))).1))
  obtain ⟨c1, c2, c3⟩ := hf_sq u
  rw [hu] at c1 c2 c3
  have hS : ∀ y, S1 (sq u) y = S1 (qt q) y := fun y => by simp only [S1, c1]
  refine ⟨.inr (ep, u), ⟨hX, fun i => ⟨(hep i).1, by rw [c1]; exact hc i⟩, by rw [hS]; exact h2, ?_⟩, fun y hy => ⟨hy.1, fun i => by rw [← c1]; exact (hy.2.1 i).2, by rw [← hS]; exact hy.2.2.1⟩⟩
  rw [Hf, hh, c2, c3]
  by_cases h0 : 0 ≤ (x (p1 (qt q))).1 + (x (n1 (qt q))).1
  · simp only [h0, decide_true, if_true]; push_cast; rwa [one_mul]
  · simp only [h0, decide_false, Bool.false_eq_true, if_false]; push_cast; push Not at h0; linarith

/-- deep points lie in exactly one end -/
lemma deep {x : E8} (hx : x ∈ XX) (hG : 2 < G x) : ∃ q, x ∈ NN q ∧ ∀ i, 0 < (chi (qt q) i : ℝ) * (x i).1 := by
  classical
  have hne : ∀ i, (x i).1 ≠ 0 := by
    have h := hx.2.1
    have a0 := abs_le.mp (XX_le hx 0); have a1 := abs_le.mp (XX_le hx 1); have a2 := abs_le.mp (XX_le hx 2); have a3 := abs_le.mp (XX_le hx 3)
    rw [G] at hG
    intro i hi
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi <;> rw [hi] at hG h <;> rw [abs_zero] at hG
    · rcases abs_cases (x 1).1 with c | c <;> rcases abs_cases (x 2).1 with d | d <;> rcases abs_cases (x 3).1 with e | e <;> linarith
    · rcases abs_cases (x 0).1 with c | c <;> rcases abs_cases (x 2).1 with d | d <;> rcases abs_cases (x 3).1 with e | e <;> linarith
    · rcases abs_cases (x 0).1 with c | c <;> rcases abs_cases (x 1).1 with d | d <;> rcases abs_cases (x 3).1 with e | e <;> linarith
    · rcases abs_cases (x 0).1 with c | c <;> rcases abs_cases (x 1).1 with d | d <;> rcases abs_cases (x 2).1 with e | e <;> linarith
  have hs := hx.2.1
  have hpos : ∃ i, 0 < (x i).1 := by
    by_contra hn; push Not at hn
    have := lt_of_le_of_ne (hn 0) (hne 0)
    linarith [hn 1, hn 2, hn 3]
  have hneg : ∃ i, ¬ 0 < (x i).1 := by
    by_contra hn; push Not at hn
    linarith [hn 0, hn 1, hn 2, hn 3]
  obtain ⟨t, _, ht, _⟩ := pat (fun i => decide (0 < (x i).1)) (by simpa using hpos) (by simpa using hneg)
  have hc : ∀ i, 0 < (chi t i : ℝ) * (x i).1 := by
    intro i
    rw [ht i]
    by_cases h0 : 0 < (x i).1
    · simp only [h0, decide_true, if_true]; push_cast; rwa [one_mul]
    · simp only [h0, decide_false, Bool.false_eq_true, if_false]; push_cast
      have := lt_of_le_of_ne (not_lt.mp h0) (hne i); linarith
  have hG' := hG
  rw [← S1_G fun i => (hc i).le] at hG
  have hsum : chi t 0 + chi t 1 + chi t 2 + chi t 3 = 0 := by
    have a0 := abs_le.mp (XX_le hx 0); have a1 := abs_le.mp (XX_le hx 1); have a2 := abs_le.mp (XX_le hx 2); have a3 := abs_le.mp (XX_le hx 3)
    have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3
    rw [S1] at hG
    rcases chi_sq t 0 with e0 | e0 <;> rcases chi_sq t 1 with e1 | e1 <;> rcases chi_sq t 2 with e2 | e2 <;> rcases chi_sq t 3 with e3 | e3 <;>
      rw [e0, e1, e2, e3] at hG ⊢ <;> rw [e0] at c0 <;> rw [e1] at c1 <;> rw [e2] at c2 <;> rw [e3] at c3 <;> push_cast at hG c0 c1 c2 c3 <;>
      first | rfl | (exfalso; linarith)
  obtain ⟨q, hq⟩ := pat2 t hsum
  refine ⟨q, ⟨hx, fun i => by rw [← hq]; exact (hc i).le, ?_⟩, fun i => by rw [← hq]; exact hc i⟩
  rw [S1_G fun i => by rw [← hq]; exact (hc i).le]; exact hG'.le

lemma CC_cover (x : E8) (hx : x ∈ XX) : ∃ k, x ∈ CC k := by
  classical
  rcases le_or_gt (G x) 2 with hG | hG
  · obtain ⟨ep, hep⟩ := exE x
    by_cases h0 : ∀ i, (x i).1 = 0
    · exact ⟨.inl (ep, 0), hx, fun i => ⟨(hep i).1, by rw [h0]; simp⟩, by simp [S1, h0], by simp [Hf, h0]⟩
    · push Not at h0
      obtain ⟨i, hi⟩ := h0
      have hs := hx.2.1
      have hpos : ∃ i, 0 < (x i).1 := by
        by_contra hn; push Not at hn
        have := lt_of_le_of_ne (hn i) hi
        have n0 := hn 0; have n1 := hn 1; have n2 := hn 2; have n3 := hn 3
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> linarith
      have hneg : ∃ i, ¬ 0 < (x i).1 := by
        by_contra hn; push Not at hn
        linarith [hn 0, hn 1, hn 2, hn 3]
      obtain ⟨t0, t1, ht0, ht1, hp, hn, hf0, hf1⟩ := pat (fun i => decide (0 < (x i).1)) (by simpa using hpos) (by simpa using hneg)
      have hc : ∀ t, (∀ k, chi t k = if decide (0 < (x k).1) = true then 1 else -1) → ∀ i, 0 ≤ (chi t i : ℝ) * (x i).1 := by
        intro t ht i
        rw [ht i]
        by_cases h0 : 0 < (x i).1
        · simp only [h0, decide_true, if_true]; push_cast; linarith
        · simp only [h0, decide_false, Bool.false_eq_true, if_false]; push_cast; linarith
      rcases le_total 0 ((x (p1 t0)).1 + (x (n1 t0)).1) with h | h
      · refine ⟨.inl (ep, t0), hx, fun i => ⟨(hep i).1, hc t0 ht0 i⟩, by rw [S1_G (hc t0 ht0)]; exact hG, ?_⟩
        rw [Hf]; rcases hf0 with e | e <;> rw [show hf (ep, t0).2 = _ from e] <;> push_cast <;> linarith
      · refine ⟨.inl (ep, t1), hx, fun i => ⟨(hep i).1, hc t1 ht1 i⟩, by rw [S1_G (hc t1 ht1)]; exact hG, ?_⟩
        rw [hp, hn] at h
        rw [Hf]; rcases hf1 with e | e <;> rw [show hf (ep, t1).2 = _ from e] <;> push_cast <;> linarith
  · obtain ⟨q, hq, _⟩ := deep hx hG
    obtain ⟨k, hk, _⟩ := NN_ends q x hq
    exact ⟨k, hk⟩

end Y
end
end Tor
end

/-! ### Part: Yc -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Y

lemma par0 : par 0 = 0 := by decide +kernel
lemma E_eq {ep ep' : Fin 16} {i : Fin 4} {b : ℝ} (h : 0 < (E ep i : ℝ) * b) (h' : 0 ≤ (E ep' i : ℝ) * b) : E ep i = E ep' i := by
  rcases E_sq ep i with e | e <;> rcases E_sq ep' i with e' | e' <;> rw [e] at h ⊢ <;> rw [e'] at h' ⊢ <;> push_cast at h h' <;> exfalso <;> linarith

lemma Sg_of {k : KK} {x : E8} (h : x ∈ CC k) : ∃ ep t, Sg ep t x ∧ Hf t x ∧ (∀ l : Fin 3, tv (ep, t) l.succ ∈ WW k) ∧
    ((S1 t x ≤ 2 ∧ tv (ep, t) 0 ∈ WW k) ∨ 2 ≤ S1 t x) := by
  rcases k with i | j
  · exact ⟨i.1, i.2, h.2.1, h.2.2.2, fun l => ⟨_, rfl⟩, Or.inl ⟨h.2.2.1, ⟨0, rfl⟩⟩⟩
  · exact ⟨j.1, sq j.2, h.2.1, h.2.2.2, fun l => ⟨_, rfl⟩, Or.inr h.2.2.1⟩

lemma star_ne {t : Fin 20} {x : E8} (hx : x ∈ XX) (hc : ∀ i, 0 ≤ (chi t i : ℝ) * (x i).1) (hG : 2 ≤ G x) :
    (∃ i, 0 < (x i).1 ∧ 0 < |(x i).1| + 1 - G x / 2) ∧ ∃ i, (x i).1 < 0 ∧ 0 < |(x i).1| + 1 - G x / 2 := by
  have h4 := G_lt hx
  have hs := hx.2.1
  have a0 := abs_le.mp (XX_le hx 0); have a1 := abs_le.mp (XX_le hx 1); have a2 := abs_le.mp (XX_le hx 2); have a3 := abs_le.mp (XX_le hx 3)
  have hS := S1_G hc
  rw [S1] at hS
  constructor
  · by_contra hn
    push Not at hn
    have hb : ∀ i, (x i).1 ≤ G x / 2 - 1 := by
      intro i
      rcases le_or_gt (x i).1 0 with h | h
      · linarith
      · have := hn i h; rw [abs_of_pos h] at this; linarith
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
    rcases chi_sq t 0 with e0 | e0 <;> rcases chi_sq t 1 with e1 | e1 <;> rcases chi_sq t 2 with e2 | e2 <;> rcases chi_sq t 3 with e3 | e3 <;>
      rw [e0, e1, e2, e3] at hS <;> push_cast at hS <;> linarith
  · by_contra hn
    push Not at hn
    have hb : ∀ i, -(x i).1 ≤ G x / 2 - 1 := by
      intro i
      rcases le_or_gt 0 (x i).1 with h | h
      · linarith
      · have := hn i h; rw [abs_of_neg h] at this; linarith
    have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
    rcases chi_sq t 0 with e0 | e0 <;> rcases chi_sq t 1 with e1 | e1 <;> rcases chi_sq t 2 with e2 | e2 <;> rcases chi_sq t 3 with e3 | e3 <;>
      rw [e0, e1, e2, e3] at hS <;> push_cast at hS <;> linarith

lemma star (x : E8) (hx : x ∈ XX) : ∃ v, ∀ k, x ∈ CC k → v ∈ WW k := by
  classical
  obtain ⟨ep, hep⟩ := exE x
  rcases lt_or_ge (G x) 2 with hG | hG
  · refine ⟨tv (ep, 0) 0, fun k hk => ?_⟩
    obtain ⟨ep', t, hs, _, _, h⟩ := Sg_of hk
    have h1 : ep = ep' := by
      refine E_inj _ _ fun i => E_eq ((hep i).2 fun h0 => ?_) (hs i).1
      have h1 := hx.1 i
      rw [h0, abs_zero, add_zero] at h1
      have := one_le' hx i
      linarith
    rcases h with h | h
    · rw [h1]; exact h.2
    · rw [S1_G fun i => (hs i).2] at h; linarith
  · obtain ⟨a, ha⟩ := bb_ex fun i => decide (0 < (x i).1 ∧ 0 < |(x i).1| + 1 - G x / 2)
    obtain ⟨b, hb⟩ := bb_ex fun i => decide ((x i).1 < 0 ∧ 0 < |(x i).1| + 1 - G x / 2)
    have ha' : ∀ i, bb a i = true ↔ (0 < (x i).1 ∧ 0 < |(x i).1| + 1 - G x / 2) := fun i => by rw [ha, decide_eq_true_iff]
    have hb' : ∀ i, bb b i = true ↔ ((x i).1 < 0 ∧ 0 < |(x i).1| + 1 - G x / 2) := fun i => by rw [hb, decide_eq_true_iff]
    refine ⟨vc ep (mn a, mn b), fun k hk => ?_⟩
    obtain ⟨ep', t, hs, hH, hW, _⟩ := Sg_of hk
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := star_ne hx (fun i => (hs i).2) hG
    have ea : ∃ k, bb a k = true := ⟨i, (ha' i).mpr hi⟩
    have eb : ∃ k, bb b k = true := ⟨j, (hb' j).mpr hj⟩
    have h1 : St1 t a b := by
      refine ⟨ea, eb, fun k hk => ?_, fun k hk => ?_⟩
      · have h1 := ((ha' k).mp hk).1
        have h2 := (hs k).2
        rcases chi_sq t k with e | e
        · exact e
        · rw [e] at h2; push_cast at h2; exfalso; linarith
      · have h1 := ((hb' k).mp hk).1
        have h2 := (hs k).2
        rcases chi_sq t k with e | e
        · rw [e] at h2; push_cast at h2; exfalso; linarith
        · exact e
    have h2 : St2 t a b := by
      rw [Hf] at hH
      constructor
      · intro e h
        obtain ⟨u1, u2⟩ := (hb' _).mp h
        rw [e] at hH; push_cast at hH
        have hp : 0 < (x (p1 t)).1 := by linarith
        refine (ha' _).mpr ⟨hp, ?_⟩
        rw [abs_of_neg u1] at u2; rw [abs_of_pos hp]; linarith
      · intro e h
        obtain ⟨u1, u2⟩ := (ha' _).mp h
        rw [e] at hH; push_cast at hH
        have hp : (x (n1 t)).1 < 0 := by linarith
        refine (hb' _).mpr ⟨hp, ?_⟩
        rw [abs_of_pos u1] at u2; rw [abs_of_neg hp]; linarith
    obtain ⟨l, hl⟩ := stair t a b h1 h2
    have hv : vc ep (mn a, mn b) = tv (ep', t) l.succ := by
      change _ = vc ep' (ch t l)
      rw [← hl]
      refine mask _ _ _ (ch_ne t l) fun k h3 h4 => E_eq ((hep k).2 fun h0 => ?_) (hs k).1
      rw [hl] at h3 h4
      have h5 := hx.1 k
      rw [h0, abs_zero, add_zero] at h5
      obtain ⟨u1, u2⟩ := (ha' _).mp (mn_mem a ea)
      obtain ⟨w1, w2⟩ := (hb' _).mp (mn_mem b eb)
      rw [abs_of_pos u1] at u2
      rw [abs_of_neg w1] at w2
      rcases abs_cases (x k).1 with c | c
      · have := (two_le hx h3).1; linarith
      · have := (two_le hx h4).2; linarith
    rw [hv]; exact hW l

lemma pp_O (ep : Fin 16) : (∀ i, ((pp (Fin.ofNat 256 ep.val)) i).1 = 0) ∧ ∀ i, ((pp (Fin.ofNat 256 ep.val)) i).2 = E ep i :=
  ⟨fun i => by rw [pp]; simp only [O_a]; norm_num, fun i => by rw [pp]; simp only [O_b]⟩
lemma pp_V (ep : Fin 16) {x : Fin 4 × Fin 4} (hx : x.1 ≠ x.2) : (∀ i, ((pp (vc ep x)) i).1 = rt x i) ∧
    ∀ i, ((pp (vc ep x)) i).2 = if i = x.1 ∨ i = x.2 then 0 else (E ep i : ℝ) :=
  ⟨fun i => by rw [pp]; simp only [pa_vc ep x hx], fun i => by rw [pp]; simp only [pb_vc ep x hx]; split_ifs <;> norm_num⟩

lemma E_abs1 (ep i) : |(E ep i : ℝ)| = 1 := by rcases E_sq ep i with e | e <;> rw [e] <;> norm_num
lemma E_mul (ep i) : (E ep i : ℝ) * E ep i = 1 := by rcases E_sq ep i with e | e <;> rw [e] <;> norm_num

lemma vO (ep : Fin 16) (t : Fin 20) : pp (Fin.ofNat 256 ep.val) ∈ CC (.inl (ep, t)) := by
  obtain ⟨h1, h2⟩ := pp_O ep
  refine ⟨⟨fun i => by rw [h1, h2, E_abs1]; norm_num, by simp only [h1]; norm_num, 0, fun h => ?_⟩, fun i => ⟨by rw [h2, E_mul]; norm_num, by rw [h1]; simp⟩,
    by simp only [S1, h1]; norm_num, by simp only [Hf, h1]; norm_num⟩
  have := E_mul ep 0
  rw [h2] at h; rw [h] at this; norm_num at this

lemma vV (ep : Fin 16) (t : Fin 20) (l : Fin 3) : pp (vc ep (ch t l)) ∈ XX ∧ Sg ep t (pp (vc ep (ch t l))) ∧
    S1 t (pp (vc ep (ch t l))) = 2 ∧ Hf t (pp (vc ep (ch t l))) := by
  have hne := ch_ne t l
  obtain ⟨h1, h2⟩ := pp_V ep hne
  refine ⟨⟨fun i => ?_, ?_, ?_⟩, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [h1, h2, rt]
    by_cases a : i = (ch t l).1
    · simp [a]
    · by_cases b : i = (ch t l).2
      · simp [b, hne.symm]
      · simp [a, b, E_abs1]
  · simp only [h1]; exact_mod_cast r_sum _ hne
  · obtain ⟨k, hk⟩ : ∃ k, ¬ (k = (ch t l).1 ∨ k = (ch t l).2) := by
      have : ∀ x y : Fin 4, ∃ k, ¬ (k = x ∨ k = y) := by decide
      exact this _ _
    refine ⟨k, fun h => ?_⟩
    rw [h2, if_neg hk] at h
    have := E_mul ep k
    rw [h] at this; norm_num at this
  · rw [h2]; split_ifs
    · simp
    · rw [E_mul]; norm_num
  · rw [h1]; exact_mod_cast r_chi t l i
  · simp only [S1, h1]; exact_mod_cast r_two t l
  · simp only [Hf, h1]; exact_mod_cast r_hf t l

lemma vert (k : KK) : ∀ v ∈ WW k, pp v ∈ CC k := by
  rcases k with ⟨ep, t⟩ | ⟨ep, u⟩
  · rintro _ ⟨l, rfl⟩
    refine Fin.cases ?_ (fun l => ?_) l
    · exact vO ep t
    · obtain ⟨h1, h2, h3, h4⟩ := vV ep t l
      exact ⟨h1, h2, h3.le, h4⟩
  · rintro _ ⟨l, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := vV ep (sq u) l
    exact ⟨h1, h2, h3.ge, h4⟩

lemma inr_sub (ep u) : CC (.inr (ep, u)) ⊆ NN (qu u) := fun x hx => by
  obtain ⟨c1, _, _⟩ := hf_sq u
  refine ⟨hx.1, fun i => by rw [← c1]; exact (hx.2.1 i).2, ?_⟩
  have := hx.2.2.1
  simp only [S1, c1] at this; exact this

lemma O_not {k : KK} {q : Fin 6} (h : CC k ⊆ NN q) (ep : Fin 16) : Fin.ofNat 256 ep.val ∉ WW k := fun hv => by
  have := (h (vert k _ hv)).2.2
  simp only [S1, (pp_O ep).1] at this; norm_num at this

lemma Fa_succ (ep t) (k : Fin 3) : tv (ep, t) ∘ k.succ.succAbove = (Fin.cons (Fin.ofNat 256 ep.val) fun l => vc ep (ch t (k.succAbove l)) : Fin 3 → Fin 256) := by
  funext l
  refine Fin.cases rfl (fun l => ?_) l
  rw [Function.comp, Fin.succ_succAbove_succ]; rfl

lemma Fa_zero (ep t) : tv (ep, t) ∘ (0 : Fin 4).succAbove = fun l => vc ep (ch t l) := by
  funext l; rw [Function.comp, Fin.zero_succAbove]; rfl

lemma V_ch {ep ep' : Fin 16} {t t' : Fin 20} (h : (fun l => vc ep' (ch t' l)) = fun l => vc ep (ch t l)) : t' = t :=
  ch_inj _ _ fun l => vc_inj (congrFun h l)

lemma sgn_sq (i) : sgn i = 1 ∨ sgn i = -1 := by
  have h : ∀ t, sgt t = 1 ∨ sgt t = -1 := by decide
  rw [sgn]
  rcases E_sq i.1 0 with a | a <;> rcases E_sq i.1 1 with b | b <;> rcases E_sq i.1 2 with c | c <;> rcases E_sq i.1 3 with d | d <;>
    rcases h i.2 with e | e <;> rw [a, b, c, d, e] <;> norm_num

/-- the cell structure of the middle level -/
def YC : Cx E8 (Fin 256) (Fin 16 × Fin 20) KK (Fin 6) 2 where
  X := XX
  p := pp
  C := CC
  W := WW
  N := NN
  c := Sum.inl
  τ := tv
  s := fun i => (sgn i : ℝ)
  conv := CC_conv
  sub := CC_sub
  closed := CC_closed
  cover := CC_cover
  vert := vert
  star := star
  ends := NN_ends
  kind := fun k => by
    rcases k with i | ⟨ep, u⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨_, inr_sub ep u⟩
  rng := fun _ => rfl
  mono := tv_mono
  sq := fun i => by rcases sgn_sq i with h | h <;> rw [h] <;> norm_num
  inj := by
    rintro ⟨ep, t⟩ ⟨ep', t'⟩ h
    have h1 : ep = ep' := z_inj _ _ (congrFun h 0)
    subst h1
    have h2 : t = t' := V_ch (ep := ep) (ep' := ep) (funext fun l => congrFun h l.succ)
    rw [h2]
  big := by
    rintro ⟨ep, t⟩ k ⟨q, hq⟩ h
    exact O_not hq ep (h ⟨0, rfl⟩)
  fac := by
    rintro ⟨ep, t⟩ k
    refine Fin.cases ?_ (fun k => ?_) k
    · cases ht : isq t
      · right
        obtain ⟨h1, h2, h3⟩ := fc0 ep t ht
        refine ⟨(fl t ep, t), 0, fun h => h2 (congrArg (fun x => x.1.1) h), ?_, ?_, ?_⟩
        · rw [Fa_zero, Fa_zero]; exact funext h1
        · have : ((sgn (ep, t) + sgn (fl t ep, t) : ℤ) : ℝ) = 0 := by rw [h3]; norm_num
          push_cast at this; simpa using this
        · rintro ⟨ep2, t2⟩ k2 h
          rw [Fa_zero] at h
          revert h
          refine Fin.cases (fun h => ?_) (fun k2 h => ?_) k2
          · rw [Fa_zero] at h
            have h4 := V_ch h
            subst h4
            rcases fc0u t2 ep ep2 (fun l => congrFun h l) with h5 | ⟨_, h5⟩
            · left; rw [h5]
            · right; rw [h5]
          · rw [Fa_succ] at h
            exact absurd (congrFun h 0) (z_ne ep2 ep t 0)
      · left
        obtain ⟨u, hu⟩ := isq_ex t ht
        refine ⟨.inr (ep, u), qu u, inr_sub ep u, fun l => ⟨l, ?_⟩⟩
        rw [Fin.zero_succAbove, hu]
    · right
      obtain ⟨h1, h2, h3⟩ := fc1 t k
      refine ⟨(ep, (ptn t k).1), (ptn t k).2.succ, fun h => h1 ?_, ?_, ?_, ?_⟩
      · exact Prod.ext (congrArg (fun x => x.1.2) h) (Fin.succ_injective _ (congrArg (fun x => x.2) h))
      · rw [Fa_succ, Fa_succ]
        congr 1; funext l; rw [h2]
      · have : ((sgt t * (-1)^(k.val+1) + sgt (ptn t k).1 * (-1)^((ptn t k).2.val+1) : ℤ) : ℝ) = 0 := by rw [h3]; norm_num
        push_cast at this
        rw [Fin.val_succ, Fin.val_succ, sgn, sgn]; push_cast
        linear_combination ((E ep 0 : ℝ) * E ep 1 * E ep 2 * E ep 3) * this
      · rintro ⟨ep2, t2⟩ k2 h
        rw [Fa_succ] at h
        revert h
        refine Fin.cases (fun h => ?_) (fun k2 h => ?_) k2
        · rw [Fa_zero] at h
          exact absurd (congrFun h 0).symm (z_ne _ _ _ 0)
        · rw [Fa_succ] at h
          have e1 : ep2 = ep := z_inj _ _ (congrFun h 0)
          subst e1
          rcases fc1u t k t2 k2 (fun l => vc_inj (congrFun h l.succ)) with h5 | h5
          · left; rw [← (Prod.mk.inj h5).1, ← (Prod.mk.inj h5).2]
          · right; rw [← h5]
  conn := by
    intro g hg
    have a1 : ∀ ep t, g (ep, t) = g (ep, par t) := by
      intro ep t
      rcases par_adj t with h | ⟨k, k', h⟩
      · rw [h, par0]
      · refine hg (ep, t) k.succ (ep, par t) k'.succ ?_ ?_
        · rw [Fa_succ, Fa_succ]; congr 1; funext l; rw [h]
        · rintro ⟨j, q, hj, hl⟩
          exact O_not hj ep (hl 0)
    have a2 : ∀ ep t, g (ep, t) = g (ep, 0) := by
      intro ep t
      rw [a1, a1, a1, a1, a1, par_it]
    have a3 : ∀ ep t, isq t = false → g (fl t ep, 0) = g (ep, 0) := by
      intro ep t ht
      rw [← a2 _ t, ← a2 ep t]
      refine (hg (ep, t) 0 (fl t ep, t) 0 ?_ ?_).symm
      · rw [Fa_zero, Fa_zero]; exact funext (fc0 ep t ht).1
      · rintro ⟨j, q, hj, hl⟩
        obtain ⟨l, h⟩ := nsq t ht q
        have h1 := (hj (vert j _ (hl l))).2.1
        rw [show tv (ep, t) ((0 : Fin 4).succAbove l) = vc ep (ch t l) from congrFun (Fa_zero ep t) l] at h1
        have h2 := (pp_V ep (ch_ne t l)).1
        rcases h with h | h
        · have := h1 (ch t l).1
          rw [h2, h, rt, if_pos rfl] at this; norm_num at this
        · have := h1 (ch t l).2
          rw [h2, h, rt, if_neg (ch_ne t l).symm, if_pos rfl] at this; norm_num at this
    have a4 : ∀ ep, g (ep, 0) = g (0, 0) := by
      intro ep
      obtain ⟨x, y, z, w, h⟩ := fl_all ep
      obtain ⟨i0, i1, i2, i3⟩ := isq4
      rw [h]
      cases x <;> cases y <;> cases z <;> cases w <;> simp only [Bool.false_eq_true, if_true, if_false, a3 _ _ i0, a3 _ _ i1, a3 _ _ i2, a3 _ _ i3]
    rintro ⟨ep, t⟩ ⟨ep', t'⟩
    rw [a2, a4, a2 ep', a4 ep']

end Y
end
end Tor
end

/-! ### Part: Hnl -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
variable {X : Type} [TopologicalSpace X]

instance dl_conn (m : ℕ) : PreconnectedSpace (Dl m) := Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
instance dl_ne (m : ℕ) : Nonempty (Dl m) := ⟨Vt m 0⟩

/-- the constant simplex -/
def cs (m : ℕ) (P : X) : Simplex X m := ContinuousMap.const _ P

/-- a 2-cycle made of constant simplices vanishes -/
lemma const_zero {w : Chain X 2} (h : ∀ τ, w τ ≠ 0 → ∃ P, τ = cs 2 P) (hb : boundary w = 0) : w = 0 := by
  funext τ
  by_contra hn
  obtain ⟨P, rfl⟩ := h τ hn
  apply hn
  have h1 := congrFun hb (cs 1 P)
  have h2 : ∀ i : Fin 3, (∑' σ : {σ : Simplex X 2 // face σ i = cs 1 P}, w σ.val) = w (cs 2 P) := by
    intro i
    rw [tsum_eq_single (⟨cs 2 P, rfl⟩ : {σ : Simplex X 2 // face σ i = cs 1 P})]
    rintro ⟨σ, hσ⟩ hne
    by_contra h3
    obtain ⟨Q, rfl⟩ := h σ h3
    apply hne
    have : Q = P := DFunLike.congr_fun hσ (Vt 1 0)
    subst this; rfl
  rw [boundary, Fin.sum_univ_three, h2, h2, h2] at h1
  norm_num at h1
  exact h1

open Classical in
/-- locally finite 3-cycles supported in the pieces of a family with totally disconnected overlaps are sums of cycles in the pieces -/
theorem split {Q : Type} [Fintype Q] (N : Q → Set X) {F : Set X} (hF : IsTotallyDisconnected F) (hN : ∀ q q', q ≠ q' → N q ∩ N q' ⊆ F)
    (hE : ∀ q (v : Chain X 3), IsLocallyFinite v → (∀ σ, v σ ≠ 0 → ∀ x, σ x ∈ N q) → boundary v = 0 → IsBoundary v)
    {y : Chain X 3} (hy : IsLocallyFinite y) (hs : ∀ σ, y σ ≠ 0 → ∃ q, ∀ x, σ x ∈ N q) (hb : boundary y = 0) : IsBoundary y := by
  have h1 : ∀ σ : Simplex X 3, ∃ q : Option Q, (y σ ≠ 0 → ∃ q', q = some q' ∧ ∀ x, σ x ∈ N q') := fun σ => by
    by_cases h : y σ = 0
    · exact ⟨none, fun h' => absurd h h'⟩
    · obtain ⟨q, hq⟩ := hs σ h; exact ⟨some q, fun _ => ⟨q, rfl, hq⟩⟩
  choose g hg using h1
  let z : Q → Chain X 3 := fun q σ => if g σ = some q then y σ else 0
  have z0 : ∀ q σ, z q σ ≠ 0 → y σ ≠ 0 ∧ g σ = some q := fun q σ h => by
    by_cases h' : g σ = some q
    · exact ⟨by simpa only [z, if_pos h'] using h, h'⟩
    · exact absurd (if_neg h') h
  have zl : ∀ q, IsLocallyFinite (z q) := fun q K hK => (hy K hK).subset fun σ hσ => ⟨(z0 q σ hσ.1).1, hσ.2⟩
  have zN : ∀ q σ, z q σ ≠ 0 → ∀ x, σ x ∈ N q := fun q σ h => by
    obtain ⟨a, b⟩ := z0 q σ h
    obtain ⟨q', c, d⟩ := hg σ a
    rw [b] at c; rw [Option.some.inj c]; exact d
  have zs : ∑ q, z q = y := by
    funext σ
    rw [Finset.sum_apply]
    by_cases h : y σ = 0
    · rw [h]; exact Finset.sum_eq_zero fun q _ => by simp only [z, h, ite_self]
    · obtain ⟨q, a, _⟩ := hg σ h
      rw [Finset.sum_eq_single q]
      · simp only [z, a, if_true]
      · intro q' _ hne; simp only [z, a]; rw [if_neg]; intro e; exact hne (Option.some.inj e).symm
      · simp
  have lfs : ∀ S : Finset Q, IsLocallyFinite (∑ q ∈ S, z q) ∧ boundary (∑ q ∈ S, z q) = ∑ q ∈ S, boundary (z q) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun K _ => by simp, by funext τ; simp [boundary]⟩
    | insert q S hq ih => rw [Finset.sum_insert hq, Finset.sum_insert hq]; exact ⟨lf_add (zl q) ih.1, by rw [bdry_add (zl q) ih.1, ih.2]⟩
  have bN : ∀ q τ, boundary (z q) τ ≠ 0 → ∀ x, τ x ∈ N q := fun q τ h x => by
    obtain ⟨σ, i, a, b⟩ := bdry_sup h
    rw [← a]; exact zN q σ b _
  have hz : ∀ q, boundary (z q) = 0 := by
    intro q
    refine const_zero (fun τ hτ => ?_) (bdry_bdry (zl q))
    have h2 : ∑ q, boundary (z q) τ = 0 := by
      have := congrFun (lfs Finset.univ).2 τ
      rw [zs, hb, Finset.sum_apply] at this; exact this.symm
    obtain ⟨q', hne, h3⟩ : ∃ q', q' ≠ q ∧ boundary (z q') τ ≠ 0 := by
      by_contra hn
      push Not at hn
      rw [Finset.sum_eq_single q (fun q' _ h => hn q' h) (by simp)] at h2
      exact hτ h2
    have h4 : ∀ x, τ x ∈ F := fun x => hN q q' hne.symm ⟨bN q τ hτ x, bN q' τ h3 x⟩
    have h5 : (Set.range τ).Subsingleton := hF _ (by rintro _ ⟨x, rfl⟩; exact h4 x) (isPreconnected_range τ.continuous)
    exact ⟨τ (Vt 2 0), ContinuousMap.ext fun x => h5 ⟨x, rfl⟩ ⟨_, rfl⟩⟩
  have h6 : ∀ q, ∃ b, IsLocallyFinite b ∧ boundary b = z q := fun q => hE q (z q) (zl q) (zN q) (hz q)
  choose b hbl hbb using h6
  have : ∀ S : Finset Q, IsLocallyFinite (∑ q ∈ S, b q) ∧ boundary (∑ q ∈ S, b q) = ∑ q ∈ S, z q := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun K _ => by simp, by funext τ; simp [boundary]⟩
    | insert q S hq ih => rw [Finset.sum_insert hq, Finset.sum_insert hq]; exact ⟨lf_add (hbl q) ih.1, by rw [bdry_add (hbl q) ih.1, ih.2, hbb]⟩
  exact ⟨_, (this Finset.univ).1, (this Finset.univ).2.trans zs⟩

end
end Tor
end

/-! ### Part: Ycn -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Y

def rr (x : E8) : ℝ := |(x 0).2| + |(x 1).2| + |(x 2).2| + |(x 3).2|
lemma rr_G {x : E8} (hx : x ∈ XX) : rr x = 4 - G x := by rw [rr, G]; linarith [hx.1 0, hx.1 1, hx.1 2, hx.1 3]

lemma co1 (i : Fin 4) : Continuous fun x : E8 => (x i).1 := continuous_fst.comp (continuous_apply i)
lemma co2 (i : Fin 4) : Continuous fun x : E8 => (x i).2 := continuous_snd.comp (continuous_apply i)
lemma rr_cont : Continuous rr := (((co2 0).abs.add (co2 1).abs).add (co2 2).abs).add (co2 3).abs
lemma G_cont : Continuous G := (((co1 0).abs.add (co1 1).abs).add (co1 2).abs).add (co1 3).abs

lemma rr_cpt {ε : ℝ} (hε : 0 < ε) : IsCompact {x : XX | ε ≤ rr x} := by
  rw [Subtype.isCompact_iff]
  have h : ((↑) '' {x : XX | ε ≤ rr x} : Set E8) = {x | (∀ i, |(x i).1| + |(x i).2| = 1) ∧ (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 = 0 ∧ ε ≤ rr x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, y.2.2.1, hy⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨x, h1, h2, ?_⟩, h3, rfl⟩
      by_contra hn; push Not at hn
      rw [rr, hn 0, hn 1, hn 2, hn 3] at h3; simp at h3; linarith
  rw [h]
  have hc : IsClosed {x : E8 | (∀ i, |(x i).1| + |(x i).2| = 1) ∧ (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 = 0 ∧ ε ≤ rr x} := by
    refine IsClosed.and ?_ (IsClosed.and ?_ ?_)
    · rw [Set.setOf_forall]; exact isClosed_iInter fun i => isClosed_eq ((co1 i).abs.add (co2 i).abs) continuous_const
    · exact isClosed_eq (((co1 0).add (co1 1)).add (co1 2) |>.add (co1 3)) continuous_const
    · exact isClosed_le continuous_const rr_cont
  refine (isCompact_univ_pi fun _ : Fin 4 => (isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset hc ?_
  rintro x ⟨h1, _, _⟩ i _
  have := h1 i
  exact ⟨abs_le.mp (by linarith [abs_nonneg (x i).2]), abs_le.mp (by linarith [abs_nonneg (x i).1])⟩

def apx (q : Fin 6) : E8 := fun i => ((chi (qt q) i : ℝ), 0)

def NX (q : Fin 6) : Set XX := {x | (x : E8) ∈ NN q}

lemma cone_mem (q : Fin 6) {x : E8} (hx : x ∈ NN q) {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1) :
    apx q + l • (x - apx q) ∈ NN q ∧ rr (apx q + l • (x - apx q)) = l * rr x := by
  obtain ⟨hX, hc, h2⟩ := hx
  have e1 : ∀ i, ((apx q + l • (x - apx q)) i).1 = chi (qt q) i + l * ((x i).1 - chi (qt q) i) := fun i => rfl
  have e2 : ∀ i, ((apx q + l • (x - apx q)) i).2 = l * (x i).2 := fun i => by
    change 0 + l * ((x i).2 - 0) = _; ring
  have sq1 : ∀ i, (chi (qt q) i : ℝ) * chi (qt q) i = 1 := fun i => by rcases chi_sq (qt q) i with e | e <;> rw [e] <;> norm_num
  have e3 : ∀ i, (chi (qt q) i : ℝ) * ((apx q + l • (x - apx q)) i).1 = (1 - l) + l * (chi (qt q) i * (x i).1) := fun i => by
    rw [e1]; linear_combination (1 - l) * sq1 i
  have hc' : ∀ i, 0 ≤ (chi (qt q) i : ℝ) * ((apx q + l • (x - apx q)) i).1 := fun i => by
    rw [e3]; exact add_nonneg (by linarith) (mul_nonneg h0.le (hc i))
  have hr : rr (apx q + l • (x - apx q)) = l * rr x := by
    simp only [rr, e2, abs_mul, abs_of_pos h0]; ring
  refine ⟨⟨⟨fun i => ?_, ?_, ?_⟩, hc', ?_⟩, hr⟩
  · rw [chi_abs (hc' i), e3, e2, abs_mul, abs_of_pos h0]
    have := hX.1 i
    rw [chi_abs (hc i)] at this
    linear_combination l * this
  · simp only [e1]
    have h3 : ((chi (qt q) 0 + chi (qt q) 1 + chi (qt q) 2 + chi (qt q) 3 : ℤ) : ℝ) = 0 := by rw [qt_sum]; norm_num
    push_cast at h3
    linear_combination (1 - l) * h3 + l * hX.2.1
  · obtain ⟨i, hi⟩ := hX.2.2
    exact ⟨i, by rw [e2]; exact mul_ne_zero h0.ne' hi⟩
  · rw [S1, e3, e3, e3, e3]
    rw [S1] at h2
    nlinarith

def cn (q : Fin 6) : Cone XX where
  r := fun x => rr x
  B := 4
  le := fun x => by
    rw [rr_G x.2, G]; linarith [abs_nonneg ((x:E8) 0).1, abs_nonneg ((x:E8) 1).1, abs_nonneg ((x:E8) 2).1, abs_nonneg ((x:E8) 3).1]
  cont := rr_cont.comp continuous_subtype_val
  cpt := fun _ h => rr_cpt h
  pos := fun x => by rw [rr_G x.2]; linarith [G_lt x.2]
  N := NX q
  q := apx q
  mem := fun x hx l h0 h1 => by
    obtain ⟨a, b⟩ := cone_mem q hx h0 h1
    exact ⟨a.1, a, b⟩

def core : Set XX := {x | 2 ≤ rr x}
lemma core_cpt : IsCompact core := rr_cpt two_pos

lemma hout {m : ℕ} (σ : Simplex XX m) (h : ¬ hit core σ) : YC.nn σ := by
  have hG : ∀ x, 2 < G (σ x) := fun x => by
    by_contra hn
    exact h ⟨x, by change 2 ≤ rr _; rw [rr_G (σ x).2]; linarith⟩
  obtain ⟨q, hq, hp⟩ := deep (σ (Vt m 0)).2 (hG _)
  refine ⟨q, fun x => ?_⟩
  have hc : ∀ i, 0 ≤ (chi (qt q) i : ℝ) * ((σ x : E8) i).1 := by
    intro i
    by_contra hn
    push Not at hn
    have hcont : Continuous fun x => (chi (qt q) i : ℝ) * ((σ x : E8) i).1 := continuous_const.mul ((cont1 i).comp σ.continuous)
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨x, hn.le⟩ ⟨_, (hp i).le⟩
    obtain ⟨q', _, hp'⟩ := deep (σ y).2 (hG y)
    have h1 := hp' i
    have h2 : ((σ y : E8) i).1 = 0 := by
      rcases mul_eq_zero.mp hy with h | h
      · rcases chi_sq (qt q) i with e | e <;> rw [e] at h <;> norm_num at h
      · exact h
    rw [h2, mul_zero] at h1; exact lt_irrefl _ h1
  exact ⟨(σ x).2, hc, (hG x).le.trans (S1_G (x := (σ x : E8)) hc).ge⟩

lemma qt_two : ∀ q q' : Fin 6, q ≠ q' → ∃ i j k l : Fin 4, chi (qt q) i ≠ chi (qt q') i ∧ chi (qt q) j ≠ chi (qt q') j ∧
    (∀ m, m = i ∨ m = j ∨ m = k ∨ m = l) ∧ i ≠ j ∧ k ≠ l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l := by decide +kernel

def UU : Set ℝ := {-1, 0, 1}
def FF : Set XX := {x | ∀ i, ((x : E8) i).1 ∈ UU ∧ ((x : E8) i).2 ∈ UU}

lemma FF_td : IsTotallyDisconnected FF := by
  have h1 : Set.Finite {x : E8 | ∀ i, (x i).1 ∈ UU ∧ (x i).2 ∈ UU} := by
    have hU : UU.Finite := ((Set.finite_singleton _).insert _).insert _
    refine (Set.Finite.pi' fun _ : Fin 4 => hU.prod hU).subset fun x hx i => hx i
  have h2 : FF.Finite := Set.Finite.preimage Subtype.val_injective.injOn h1
  exact h2.countable.isTotallyDisconnected

lemma ov (q q' : Fin 6) (h : q ≠ q') : NX q ∩ NX q' ⊆ FF := by
  rintro ⟨x, hX⟩ ⟨⟨_, h1, h2⟩, ⟨_, h3, _⟩⟩
  simp only at h1 h2 h3
  obtain ⟨i, j, k, l, a, b, hall, d1, d2, d3, d4, d5, d6⟩ := qt_two q q' h
  have z : ∀ i, chi (qt q) i ≠ chi (qt q') i → (x i).1 = 0 := by
    intro i hi
    have p1 := h1 i
    have p2 := h3 i
    rcases chi_sq (qt q) i with e | e <;> rcases chi_sq (qt q') i with e' | e' <;> rw [e, e'] at hi <;> rw [e] at p1 <;> rw [e'] at p2 <;>
      push_cast at p1 p2 <;> first | exact absurd rfl hi | linarith
  have zi := z i a
  have zj := z j b
  rw [S1_G h1, G] at h2
  have hs := hX.2.1
  have ak := abs_le.mp (XX_le hX k)
  have al := abs_le.mp (XX_le hX l)
  have sum4 : ∀ f : Fin 4 → ℝ, f 0 + f 1 + f 2 + f 3 = f i + f j + f k + f l := by
    intro f
    have hb : ∑ m, f (![i, j, k, l] m) = ∑ m, f m := by
      refine Function.Bijective.sum_comp (Finite.surjective_iff_bijective.mp fun m => ?_) f
      rcases hall m with h | h | h | h
      · exact ⟨0, h.symm⟩
      · exact ⟨1, h.symm⟩
      · exact ⟨2, h.symm⟩
      · exact ⟨3, h.symm⟩
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hb
    exact hb.symm
  rw [sum4 fun m => (x m).1, zi, zj] at hs
  rw [sum4 fun m => |(x m).1|, zi, zj, abs_zero] at h2
  have hkl : ((x k).1 = 1 ∧ (x l).1 = -1) ∨ ((x k).1 = -1 ∧ (x l).1 = 1) := by
    rcases abs_cases (x k).1 with c | c <;> rcases abs_cases (x l).1 with d | d
    · left; constructor <;> linarith
    · left; constructor <;> linarith
    · right; constructor <;> linarith
    · right; constructor <;> linarith
  have h1' : ∀ m, (x m).1 ∈ UU := by
    intro m
    have : (x m).1 = -1 ∨ (x m).1 = 0 ∨ (x m).1 = 1 := by
      rcases hall m with h | h | h | h <;> rw [h]
      · exact Or.inr (Or.inl zi)
      · exact Or.inr (Or.inl zj)
      · rcases hkl with h | h
        · exact Or.inr (Or.inr h.1)
        · exact Or.inl h.1
      · rcases hkl with h | h
        · exact Or.inl h.2
        · exact Or.inr (Or.inr h.2)
    exact this
  intro m
  refine ⟨h1' m, ?_⟩
  have h5 := hX.1 m
  have h4 : (x m).1 = -1 ∨ (x m).1 = 0 ∨ (x m).1 = 1 := h1' m
  have h6 : (x m).2 = -1 ∨ (x m).2 = 0 ∨ (x m).2 = 1 := by
    rcases h4 with e | e | e <;> rw [e] at h5
    · rw [abs_neg, abs_one] at h5; exact Or.inr (Or.inl (abs_eq_zero.mp (by linarith)))
    · rw [abs_zero, zero_add] at h5
      rcases (abs_eq (by norm_num)).mp h5 with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · rw [abs_one] at h5; exact Or.inr (Or.inl (abs_eq_zero.mp (by linarith)))
  exact h6

lemma hnull (y : Chain XX 3) (hy : IsLocallyFinite y) (hs : ∀ σ, y σ ≠ 0 → YC.nn σ) (hb : boundary y = 0) : IsBoundary y :=
  split NX FF_td ov (fun q v hv hN hb => by
    obtain ⟨b, h1, _, h3, _⟩ := (cn q).esc hv hN hb
    exact ⟨b, h1, h3⟩) hy hs hb

end Y
end
end Tor
end

/-! ### Part: Tb2 -/
section
namespace Tor
open Finset
namespace Y
/-- the indices in the order: smaller, larger positive one; smaller, larger negative one -/
def ri : Fin 6 → Fin 4 → Fin 4 := ![![0,1,2,3], ![0,2,1,3], ![0,3,1,2], ![1,2,0,3], ![1,3,0,2], ![2,3,0,1]]
def ro : Fin 6 → Fin 4 → Fin 4 := ![![0,1,2,3], ![0,2,1,3], ![0,2,3,1], ![2,0,1,3], ![2,0,3,1], ![2,3,0,1]]
def s0 : Fin 4 → ℤ := ![1,-1,-1,1]
def s1 : Fin 4 → ℤ := ![-1,-1,1,1]
def sl : Fin 4 → ℤ := ![1,-1,1,-1]
/-- signs of the cell over a pair of edges -/
def epJ (q : Fin 6) (i j : Fin 4) : Fin 16 := Fin.ofNat 16 ((if s1 i = -1 then 2^(ri q 0).val else 0) + (if s0 i = -1 then 2^(ri q 1).val else 0)
  + (if s1 j = -1 then 2^(ri q 2).val else 0) + (if s0 j = -1 then 2^(ri q 3).val else 0))
def uJ (q : Fin 6) (c : Fin 2) : Fin 12 := Fin.ofNat 12 (2 * q.val + c.val)
/-- orientation of an end -/
def sQ (q : Fin 6) : ℤ := sgt (sq (uJ q 0)) * sgn (epJ q 0 0, 0)
def sc : Fin 2 → ℤ := ![1,-1]

lemma ro_ri : ∀ q r, ro q (ri q r) = r := by decide +kernel
lemma ri_ro : ∀ q k, ri q (ro q k) = k := by decide +kernel
lemma ep_E : ∀ q i j, E (epJ q i j) (ri q 0) = s1 i ∧ E (epJ q i j) (ri q 1) = s0 i ∧ E (epJ q i j) (ri q 2) = s1 j ∧ E (epJ q i j) (ri q 3) = s0 j := by decide +kernel
lemma chi_ri : ∀ q, chi (qt q) (ri q 0) = 1 ∧ chi (qt q) (ri q 1) = 1 ∧ chi (qt q) (ri q 2) = -1 ∧ chi (qt q) (ri q 3) = -1 := by decide +kernel
lemma ch0 : ∀ q, ch (sq (uJ q 0)) 0 = (ri q 0, ri q 2) ∧ ch (sq (uJ q 0)) 1 = (ri q 0, ri q 3) ∧ ch (sq (uJ q 0)) 2 = (ri q 1, ri q 3) := by decide +kernel
lemma ch1 : ∀ q, ch (sq (uJ q 1)) 0 = (ri q 0, ri q 2) ∧ ch (sq (uJ q 1)) 1 = (ri q 1, ri q 2) ∧ ch (sq (uJ q 1)) 2 = (ri q 1, ri q 3) := by decide +kernel
lemma sgnJ : ∀ q i j c, sgn (epJ q i j, sq (uJ q c)) = sQ q * (sl i * sl j * sc c) := by decide +kernel
lemma sQ_sq : ∀ q, sQ q = 1 ∨ sQ q = -1 := by decide +kernel
lemma uJ_bij : Function.Bijective fun x : Fin 6 × Fin 2 => uJ x.1 x.2 := by decide +kernel
lemma epJ_bij : ∀ q, Function.Bijective fun x : Fin 4 × Fin 4 => epJ q x.1 x.2 := by decide +kernel
lemma ptn_inv : ∀ t k, ptn (ptn t k).1 (ptn t k).2 = (t, k) := by decide +kernel
lemma fl_inv : ∀ t ep, fl t (fl t ep) = ep := by decide +kernel
lemma sq_iff : ∀ t, isq t = true ↔ ∃ u, sq u = t := by decide +kernel
lemma sq_inj : Function.Injective sq := by decide +kernel
end Y
end Tor
end

/-! ### Part: Bdu -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Y

lemma e_cast {m : ℕ} {t t' : Fin m → Fin 256} (h : ∀ l, t l = t' l) : e t = e t' := by rw [funext h]

/-- a sum with a sign-reversing fixed-point free involution -/
lemma inv0 {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℝ M] (g : ι → ι) (hg : ∀ x, g (g x) = x) (F : ι → M) (h : ∀ x, F x + F (g x) = 0) :
    ∑ x, F x = 0 := by
  have h1 : ∑ x, F (g x) = ∑ x, F x := Function.Bijective.sum_comp (Function.Involutive.bijective hg) F
  have h2 : ∑ x, F x + ∑ x, F (g x) = 0 := by rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun x _ => h x
  rw [h1, ← two_smul ℝ] at h2
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

def out (ep : Fin 16) (t : Fin 20) : T (Fin 256) 3 := (sgn (ep, t) : ℝ) • e (fun l => vc ep (ch t l))

lemma d_s0 : d 3 (YC.cmb YC.s) = ∑ x : Fin 16 × Fin 12, out x.1 (sq x.2) := by
  have h1 : d 3 (YC.cmb YC.s) = ∑ i : Fin 16 × Fin 20, (sgn i : ℝ) • ∑ k : Fin 4, ((-1:ℝ)^k.val) • e (tv i ∘ k.succAbove) := by
    rw [Cx.cmb, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, d_e]; rfl
  have h2 : ∀ i : Fin 16 × Fin 20, (sgn i : ℝ) • ∑ k : Fin 4, ((-1:ℝ)^k.val) • (e (tv i ∘ k.succAbove) : T (Fin 256) 3) =
      out i.1 i.2 + ∑ k : Fin 3, ((sgn i : ℝ) * (-1)^(k.val+1)) • e (tv i ∘ k.succ.succAbove) := by
    rintro ⟨ep, t⟩
    rw [Fin.sum_univ_succ, smul_add, Finset.smul_sum]
    congr 1
    · rw [Fin.val_zero, pow_zero, one_smul, out, Fa_zero]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, Fin.val_succ]
  have h3 : ∑ i : Fin 16 × Fin 20, ∑ k : Fin 3, ((sgn i : ℝ) * (-1)^(k.val+1)) • (e (tv i ∘ k.succ.succAbove) : T (Fin 256) 3) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun ep _ => ?_
    rw [← Fintype.sum_prod_type (f := fun x : Fin 20 × Fin 3 => ((sgn (ep, x.1) : ℝ) * (-1)^(x.2.val+1)) • (e (tv (ep, x.1) ∘ x.2.succ.succAbove) : T (Fin 256) 3))]
    refine inv0 (fun x => ptn x.1 x.2) (fun x => ptn_inv x.1 x.2) _ fun x => ?_
    obtain ⟨t, k⟩ := x
    obtain ⟨_, a, b⟩ := fc1 t k
    have b' : ((sgt t * (-1)^(k.val+1) + sgt (ptn t k).1 * (-1)^((ptn t k).2.val+1) : ℤ) : ℝ) = 0 := by rw [b]; norm_num
    push_cast at b'
    have c : (e (tv (ep, (ptn t k).1) ∘ (ptn t k).2.succ.succAbove) : T (Fin 256) 3) = e (tv (ep, t) ∘ k.succ.succAbove) := by
      rw [Fa_succ, Fa_succ]; congr 2; funext l; rw [a]
    simp only
    rw [c, ← add_smul, sgn, sgn]; push_cast
    rw [show ((E ep 0 : ℝ) * E ep 1 * E ep 2 * E ep 3 * sgt t) * (-1)^(k.val+1) + (E ep 0 * E ep 1 * E ep 2 * E ep 3 * sgt (ptn t k).1) * (-1)^((ptn t k).2.val+1) = 0 by
      linear_combination ((E ep 0 : ℝ) * E ep 1 * E ep 2 * E ep 3) * b', zero_smul]
  have h4 : ∀ t, isq t = false → ∑ ep, out ep t = 0 := by
    intro t ht
    refine inv0 (fl t) (fl_inv t) _ fun ep => ?_
    obtain ⟨a, _, b⟩ := fc0 ep t ht
    have b' : ((sgn (ep, t) + sgn (fl t ep, t) : ℤ) : ℝ) = 0 := by rw [b]; norm_num
    push_cast at b'
    rw [out, out, funext a, ← add_smul, b', zero_smul]
  rw [h1, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, h3, add_zero, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only
  symm
  refine Finset.sum_of_injOn sq (fun _ _ _ _ h => sq_inj h) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun t _ ht => h4 t ?_) (fun _ _ => rfl)
  by_contra hn
  obtain ⟨u, hu⟩ := (sq_iff t).mp (by simpa using hn)
  exact ht ⟨u, Finset.mem_coe.mpr (Finset.mem_univ _), hu⟩

/-- index set of the triangles of a torus -/
abbrev JJ := (Fin 4 × Fin 4) × Fin 2

lemma d_s1 : d 3 (YC.cmb YC.s) = ∑ q : Fin 6, (sQ q : ℝ) • ∑ x : JJ, ((sl x.1.1 * sl x.1.2 * sc x.2 : ℤ) : ℝ) •
    e (fun l => vc (epJ q x.1.1 x.1.2) (ch (sq (uJ q x.2)) l)) := by
  rw [d_s0, Fintype.sum_prod_type_right, ← Function.Bijective.sum_comp uJ_bij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Function.Bijective.sum_comp (epJ_bij q), Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [out, sgnJ, smul_smul]; push_cast; rfl

def ev : Fin 4 → ℝ := ![0,2,2,4]
def od : Fin 4 → ℝ := ![1,1,3,3]
/-- the triangles on the cover -/
def trJ (x : JJ) : Fin 3 → P3 := if x.2 = 0 then ![pt 0 (ev x.1.1) (ev x.1.2), pt 0 (ev x.1.1) (od x.1.2), pt 0 (od x.1.1) (od x.1.2)]
  else ![pt 0 (ev x.1.1) (ev x.1.2), pt 0 (od x.1.1) (ev x.1.2), pt 0 (od x.1.1) (od x.1.2)]

lemma pr2 (f g : ℝ → P3) (v : Fin 2 → ℝ) : pr f g 2 (e v) = e ![f (v 0), g (v 0), g (v 1)] - e ![f (v 0), f (v 1), g (v 1)] := by
  have h1 : pr f g 1 (e (Fin.tail v)) = e ![f (v 1), g (v 1)] := by
    rw [pr, lft_e, pr, LinearMap.zero_apply, map_zero, sub_zero]
    congr 1; funext i; fin_cases i <;> rfl
  rw [pr, lft_e, h1, cone_e]
  congr 2 <;> · funext i; fin_cases i <;> rfl

lemma lam_s : lam = ∑ i : Fin 4, (sl i : ℝ) • e ![ev i, od i] := by
  rw [Fin.sum_univ_four, lam]
  simp [sl, ev, od, sub_eq_add_neg]

lemma bet_s : bet = ∑ x : JJ, ((sl x.1.1 * sl x.1.2 * sc x.2 : ℤ) : ℝ) • e (trJ x) := by
  have h1 : ∀ μ, Xr 0 lam μ = ∑ i : Fin 4, (sl i : ℝ) • Xr 0 (e ![ev i, od i]) μ := by
    intro μ
    have : Xr 0 lam = ∑ i : Fin 4, (sl i : ℝ) • Xr 0 (e ![ev i, od i]) := by
      apply ext_e; intro v
      rw [Xr_e, lam_s, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, Xr_e]
    rw [this, LinearMap.sum_apply]; rfl
  have h2 : ∀ i j, Xr 0 (e ![ev i, od i]) (e ![ev j, od j]) = e (trJ ((i,j),0)) - e (trJ ((i,j),1)) := by
    intro i j
    rw [Xr_e, pr2]; rfl
  rw [bet, h1, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [lam_s]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, h2, Fin.sum_univ_two, smul_smul, smul_sub, sub_eq_add_neg, ← neg_smul]
  simp [sc]

end Y
end
end Tor
end

/-! ### Part: Tri -/
section
namespace Tor
noncomputable section
/-- the triangle wave of period 4 -/
def tri (t : ℝ) : ℝ := 2 / Real.pi * Real.arcsin (Real.cos (Real.pi / 2 * t))

lemma tri_cont : Continuous tri := continuous_const.mul (Real.continuous_arcsin.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))

lemma tri_per (t : ℝ) : tri (t + 4) = tri t := by
  rw [tri, tri, show Real.pi / 2 * (t + 4) = Real.pi / 2 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]

lemma tri_a {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2) : tri t = 1 - t := by
  have hp := Real.pi_pos
  rw [tri, ← Real.sin_pi_div_two_sub, Real.arcsin_sin (by nlinarith) (by nlinarith)]
  field_simp

lemma tri_b {t : ℝ} (h0 : 2 ≤ t) (h2 : t ≤ 4) : tri t = t - 3 := by
  have hp := Real.pi_pos
  rw [tri, ← Real.cos_two_pi_sub, ← Real.sin_pi_div_two_sub, Real.arcsin_sin (by nlinarith) (by nlinarith)]
  field_simp; ring

lemma abs_arcsin (x : ℝ) : |Real.arcsin x| = Real.arcsin |x| := by
  rcases abs_cases x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
  · exact abs_of_nonneg (Real.arcsin_nonneg.mpr h')
  · rw [Real.arcsin_neg]; exact abs_of_nonpos (Real.arcsin_nonpos.mpr h'.le)

lemma tri_abs (t : ℝ) : |tri t| + |tri (t + 1)| = 1 := by
  have hp := Real.pi_pos
  rw [tri, tri, show Real.pi / 2 * (t + 1) = Real.pi / 2 * t + Real.pi / 2 by ring, Real.cos_add_pi_div_two, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / Real.pi),
    abs_arcsin, abs_arcsin, abs_neg]
  set u := Real.pi / 2 * t
  have h : |Real.sin u| = Real.sqrt (1 - |Real.cos u|^2) := by
    rw [sq_abs, ← Real.abs_sin_eq_sqrt_one_sub_cos_sq]
  rw [h, ← Real.arccos_eq_arcsin (abs_nonneg _), Real.arccos]
  field_simp; ring
end
end Tor
end

/-! ### Part: Pcu -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Y

def wv (a b : ℝ) : Fin 4 → ℝ := ![tri (a+1), tri a, tri (b+1), tri b]
def lv (h : ℝ) : ℝ := min 1 (Real.exp (-h))
lemma lv_pos (h) : 0 < lv h := lt_min one_pos (Real.exp_pos _)
lemma lv_le (h) : lv h ≤ 1 := min_le_left _ _
def P0 (q : Fin 6) (x : ℝ × ℝ × ℝ) : E8 := fun k => ((chi (qt q) k : ℝ) * (1 - |lv x.2.2 * wv x.1 x.2.1 (ro q k)|), lv x.2.2 * wv x.1 x.2.1 (ro q k))

lemma sum_ri (q : Fin 6) (f : Fin 4 → ℝ) : f 0 + f 1 + f 2 + f 3 = f (ri q 0) + f (ri q 1) + f (ri q 2) + f (ri q 3) := by
  have h := Function.Bijective.sum_comp (Function.bijective_iff_has_inverse.mpr ⟨ro q, ro_ri q, ri_ro q⟩) f
  rw [Fin.sum_univ_four, Fin.sum_univ_four] at h; exact h.symm

lemma wv_le (a b r) : |wv a b r| ≤ 1 := by
  have h1 := tri_abs a; have h2 := tri_abs b
  have a0 := abs_nonneg (tri a); have a1 := abs_nonneg (tri (a+1)); have b0 := abs_nonneg (tri b); have b1 := abs_nonneg (tri (b+1))
  fin_cases r <;> simp only [wv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> linarith

lemma P0_mem (q : Fin 6) (x : ℝ × ℝ × ℝ) : P0 q x ∈ NN q ∧ rr (P0 q x) = 2 * lv x.2.2 := by
  obtain ⟨a, b, h⟩ := x
  have l0 := lv_pos h
  have l1 := lv_le h
  have hb : ∀ k, |lv h * wv a b (ro q k)| ≤ 1 := fun k => by
    rw [abs_mul, abs_of_pos l0]; exact mul_le_one₀ l1 (abs_nonneg _) (wv_le _ _ _)
  have sq1 : ∀ i, (chi (qt q) i : ℝ) * chi (qt q) i = 1 := fun i => by rcases chi_sq (qt q) i with e | e <;> rw [e] <;> norm_num
  have e3 : ∀ k, (chi (qt q) k : ℝ) * (P0 q (a,b,h) k).1 = 1 - |lv h * wv a b (ro q k)| := fun k => by
    simp only [P0]; rw [← mul_assoc, sq1, one_mul]
  have hc : ∀ k, 0 ≤ (chi (qt q) k : ℝ) * (P0 q (a,b,h) k).1 := fun k => by rw [e3]; linarith [hb k]
  have hw : |wv a b 0| + |wv a b 1| + |wv a b 2| + |wv a b 3| = 2 := by
    have h1 := tri_abs a; have h2 := tri_abs b
    simp only [wv, Matrix.cons_val]; linarith
  have hr : rr (P0 q (a,b,h)) = 2 * lv h := by
    change |lv h * wv a b (ro q 0)| + |lv h * wv a b (ro q 1)| + |lv h * wv a b (ro q 2)| + |lv h * wv a b (ro q 3)| = _
    rw [sum_ri q fun k => |lv h * wv a b (ro q k)|]
    simp only [ro_ri, abs_mul, abs_of_pos l0]; linear_combination lv h * hw
  have hX : P0 q (a,b,h) ∈ XX := by
    refine ⟨fun k => ?_, ?_, ?_⟩
    · rw [chi_abs (hc k), e3]; simp only [P0]; ring
    · rw [sum_ri q fun k => (P0 q (a,b,h) k).1]
      obtain ⟨c0, c1, c2, c3⟩ := chi_ri q
      simp only [P0, ro_ri, c0, c1, c2, c3, abs_mul, abs_of_pos l0]
      have h1 := tri_abs a; have h2 := tri_abs b
      simp only [wv, Matrix.cons_val]; push_cast; linear_combination lv h * h2 - lv h * h1
    · by_contra hn
      push Not at hn
      rw [rr, hn 0, hn 1, hn 2, hn 3] at hr; simp at hr; linarith
  refine ⟨⟨hX, hc, ?_⟩, hr⟩
  rw [S1_G hc]
  have := rr_G hX
  rw [hr] at this; linarith

lemma P0_cont (q : Fin 6) : Continuous (P0 q) := by
  have hl : Continuous fun x : ℝ × ℝ × ℝ => lv x.2.2 := continuous_const.min (Real.continuous_exp.comp (continuous_snd.comp continuous_snd).neg)
  have hw : ∀ r, Continuous fun x : ℝ × ℝ × ℝ => wv x.1 x.2.1 r := by
    intro r
    have c1 : Continuous fun x : ℝ × ℝ × ℝ => x.2.1 := continuous_fst.comp continuous_snd
    fin_cases r
    · exact tri_cont.comp (continuous_fst.add continuous_const)
    · exact tri_cont.comp continuous_fst
    · exact tri_cont.comp (c1.add continuous_const)
    · exact tri_cont.comp c1
  refine continuous_pi fun k => ?_
  have := hl.mul (hw (ro q k))
  exact (continuous_const.mul (continuous_const.sub this.abs)).prodMk this

/-- the covering of an end -/
def pq (q : Fin 6) : C(P3, XX) := ⟨fun x => ⟨P0 q x.1, (P0_mem q x.1).1.1⟩, ((P0_cont q).comp continuous_subtype_val).subtype_mk _⟩

lemma wv_per (a b) : wv (a+4) b = wv a b ∧ wv a (b+4) = wv a b := by
  constructor <;> simp only [wv, tri_per, show ∀ a : ℝ, a + 4 + 1 = a + 1 + 4 from fun a => by ring]

lemma tri_ev (i : Fin 4) {w0 w1 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h : w0 + w1 = 1) :
    tri (w0 * ev i + w1 * od i) = w0 * s0 i ∧ tri (w0 * ev i + w1 * od i + 1) = w1 * s1 i := by
  have e0 : w0 = 1 - w1 := by linarith
  subst e0
  fin_cases i <;> simp only [ev, od, s0, s1, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> push_cast <;> constructor
  · rw [tri_a (by linarith) (by linarith)]; ring
  · rw [tri_a (by linarith) (by linarith)]; ring
  · rw [tri_a (by linarith) (by linarith)]; ring
  · rw [tri_b (by linarith) (by linarith)]; ring
  · rw [tri_b (by linarith) (by linarith)]; ring
  · rw [tri_b (by linarith) (by linarith)]; ring
  · rw [tri_b (by linarith) (by linarith)]; ring
  · rw [show (1 - w1) * 4 + w1 * 3 + 1 = (1 - w1) + 4 by ring, tri_per, tri_a (by linarith) (by linarith)]; ring

lemma ri_ne (q r r') : (ri q r = ri q r') = (r = r') := propext ⟨fun h => by rw [← ro_ri q r, h, ro_ri], fun h => by rw [h]⟩

lemma abs_s (i : Fin 4) {w : ℝ} (h : 0 ≤ w) : |w * s0 i| = w ∧ |w * s1 i| = w := by
  rw [abs_mul, abs_mul, abs_of_nonneg h]
  fin_cases i <;> simp [s0, s1]

/-- on the triangles the covering is affine -/
lemma P0_aff (q : Fin 6) (x : JJ) (w : Dl 2) : P0 q (∑ l, w.val l • (trJ x l : ℝ × ℝ × ℝ)) =
    YC.aff (fun l => vc (epJ q x.1.1 x.1.2) (ch (sq (uJ q x.2)) l)) w := by
  obtain ⟨⟨i, j⟩, c⟩ := x
  have w0 := w.2.1 0; have w1 := w.2.1 1; have w2 := w.2.1 2
  have hs := w.2.2
  rw [Fin.sum_univ_three] at hs
  generalize hg : w.val = g at *
  change 0 ≤ g 0 at w0; change 0 ≤ g 1 at w1; change 0 ≤ g 2 at w2
  obtain ⟨E0, E1, E2, E3⟩ := ep_E q i j
  obtain ⟨c0, c1, c2, c3⟩ := chi_ri q
  have l0 : lv 0 = 1 := by simp [lv]
  funext k
  obtain ⟨r, rfl⟩ : ∃ r, ri q r = k := ⟨_, ri_ro q k⟩
  have hR : YC.aff (fun l => vc (epJ q i j) (ch (sq (uJ q c)) l)) w (ri q r) =
      (∑ l, g l * (rt (ch (sq (uJ q c)) l) (ri q r) : ℝ), ∑ l, g l * (if ri q r = (ch (sq (uJ q c)) l).1 ∨ ri q r = (ch (sq (uJ q c)) l).2 then 0 else (E (epJ q i j) (ri q r) : ℝ))) := by
    rw [Cx.aff, hg, Finset.sum_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    have hv := fun l => pp_V (epJ q i j) (ch_ne (sq (uJ q c)) l)
    refine Prod.ext ?_ ?_
    · rw [← (hv 0).1, ← (hv 1).1, ← (hv 2).1]; rfl
    · rw [← (hv 0).2, ← (hv 1).2, ← (hv 2).2]; rfl
  simp only
  rw [hR]
  fin_cases c
  · obtain ⟨d0, d1, d2⟩ := ch0 q
    have hL : ∑ l, g l • (trJ ((i,j),0) l : ℝ × ℝ × ℝ) = ((g 0 + g 1) * ev i + g 2 * od i, g 0 * ev j + (g 1 + g 2) * od j, 0) := by
      rw [Fin.sum_univ_three]
      simp only [trJ, if_true, pt, Matrix.cons_val]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
    obtain ⟨t1, t2⟩ := tri_ev i (w0 := g 0 + g 1) (w1 := g 2) (by linarith) w2 (by linarith)
    obtain ⟨t3, t4⟩ := tri_ev j (w0 := g 0) (w1 := g 1 + g 2) w0 (by linarith) (by linarith)
    obtain ⟨a1, _⟩ := abs_s i (add_nonneg w0 w1); obtain ⟨_, a2⟩ := abs_s i w2
    obtain ⟨a3, _⟩ := abs_s j w0; obtain ⟨_, a4⟩ := abs_s j (add_nonneg w1 w2)
    simp only [Fin.zero_eta, Fin.isValue]
    rw [hL, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [d0, d1, d2, P0, ro_ri, l0, one_mul, rt, ri_ne]
    fin_cases r <;> simp only [wv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, t1, t2, t3, t4, a1, a2, a3, a4, c0, c1, c2, c3, E0, E1, E2, E3] <;>
      refine Prod.ext ?_ ?_ <;> simp <;> linarith
  · obtain ⟨d0, d1, d2⟩ := ch1 q
    have hL : ∑ l, g l • (trJ ((i,j),1) l : ℝ × ℝ × ℝ) = (g 0 * ev i + (g 1 + g 2) * od i, (g 0 + g 1) * ev j + g 2 * od j, 0) := by
      rw [Fin.sum_univ_three]
      simp only [trJ, one_ne_zero, if_false, pt, Matrix.cons_val]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
    obtain ⟨t1, t2⟩ := tri_ev i (w0 := g 0) (w1 := g 1 + g 2) w0 (by linarith) (by linarith)
    obtain ⟨t3, t4⟩ := tri_ev j (w0 := g 0 + g 1) (w1 := g 2) (by linarith) w2 (by linarith)
    obtain ⟨a1, _⟩ := abs_s i w0; obtain ⟨_, a2⟩ := abs_s i (add_nonneg w1 w2)
    obtain ⟨a3, _⟩ := abs_s j (add_nonneg w0 w1); obtain ⟨_, a4⟩ := abs_s j w2
    simp only [Fin.mk_one, Fin.isValue]
    rw [hL, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [d0, d1, d2, P0, ro_ri, l0, one_mul, rt, ri_ne]
    fin_cases r <;> simp only [wv, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, t1, t2, t3, t4, a1, a2, a3, a4, c0, c1, c2, c3, E0, E1, E2, E3] <;>
      refine Prod.ext ?_ ?_ <;> simp <;> linarith

/-- the torus cycle at the mouth of an end -/
def bq (q : Fin 6) : Chains XX 2 := Pp (pq q) 0 2 bet

lemma bd_u : bd XX 2 YC.u0 = ∑ q : Fin 6, (sQ q : ℝ) • bq q := by
  change bd YC.X 2 (YC.Rz 3 (YC.cmb YC.s)) = _
  rw [YC.Rz_d (YC.cmb_tk _), d_s1, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, bq, bet_s, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, map_smul]
  congr 1
  have htk : YC.tk (fun l => vc (epJ q x.1.1 x.1.2) (ch (sq (uJ q x.2)) l)) := ⟨.inr (epJ q x.1.1 x.1.2, uJ q x.2), fun l => ⟨l, rfl⟩⟩
  rw [YC.Rz_e (YC.tk_X htk), Pp, LinearMap.comp_apply, LinearMap.comp_apply, mp_e, re_e, push_sg]
  congr 1
  ext w : 1
  exact Subtype.ext (P0_aff q x w).symm

end Y
end
end Tor
end

/-! ### Part: Yfn -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section

/-- finite combinations of locally finite chains -/
lemma lin {X : Type} [TopologicalSpace X] {Q : Type} {m : ℕ} (a : Q → ℝ) (t : Q → Chain X (m+1)) (ht : ∀ q, IsLocallyFinite (t q)) (S : Finset Q) :
    IsLocallyFinite (∑ q ∈ S, a q • t q) ∧ boundary (∑ q ∈ S, a q • t q) = ∑ q ∈ S, a q • boundary (t q) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun K _ => by simp, by funext τ; simp [boundary]⟩
  | insert q S hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    exact ⟨lf_add (lf_smul _ (ht q)) ih.1, by rw [bdry_add (lf_smul _ (ht q)) ih.1, ih.2, bdry_smul]⟩

lemma lin_ne {X : Type} [TopologicalSpace X] {Q : Type} {m : ℕ} {a : Q → ℝ} {t : Q → Chain X m} {S : Finset Q} {σ} (h : (∑ q ∈ S, a q • t q) σ ≠ 0) :
    ∃ q, t q σ ≠ 0 := by
  by_contra hn
  push Not at hn
  apply h
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun q _ => by rw [Pi.smul_apply, hn q, smul_zero]

lemma Zbet : bet ∈ Zc := by
  rw [Y.bet_s]
  refine AddSubgroup.sum_mem _ fun x _ => Zc_smul _ (Zc_single _)

namespace Y
lemma Zbq (q) : bq q ∈ Zc := by
  refine Zc_map _ (fun v => ?_) Zbet
  change Pp (pq q) 0 2 (e v) ∈ _
  rw [Pp, LinearMap.comp_apply, LinearMap.comp_apply, mp_e, re_e, push_sg]
  exact Zc_single _

/-- the middle level has a fundamental cycle homologous to a summable chain -/
theorem fin_norm : ∃ z c : Chain XX 3, IsFundamental z ∧ IsLocallyFinite c ∧ IsBoundary (c - z) ∧ Summable fun σ => |c σ| := by
  have h1 : ∀ q, ∃ t : Chain XX 3, IsLocallyFinite t ∧ (∀ σ, t σ ≠ 0 → ∀ x, σ x ∈ NX q) ∧ boundary t = ⇑(bq q) ∧ Summable fun σ => |t σ| := by
    intro q
    refine cusp (pq q) (fun x => ?_) (fun x => ?_) (fun x => rr x) (fun x => ?_) (fun K hK => ?_) (NX q) (fun x => (P0_mem q x.1).1)
    · apply Subtype.ext; change P0 q (x.1.1 + 4, x.1.2.1, x.1.2.2) = P0 q (x.1.1, x.1.2.1, x.1.2.2)
      funext k; unfold P0; dsimp only; rw [(wv_per x.1.1 x.1.2.1).1]
    · apply Subtype.ext; change P0 q (x.1.1, x.1.2.1 + 4, x.1.2.2) = P0 q (x.1.1, x.1.2.1, x.1.2.2)
      funext k; unfold P0; dsimp only; rw [(wv_per x.1.1 x.1.2.1).2]
    · change rr (P0 q x.1) ≤ _
      rw [(P0_mem q x.1).2]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
    · obtain ⟨ε, h0, h⟩ := (cn q).cpt_pos hK
      exact ⟨ε, h0, h⟩
  choose t1 l1 N1 b1 s1 using h1
  have h0 : ∀ q, ∃ t : Chain XX 3, IsLocallyFinite t ∧ (∀ σ, t σ ≠ 0 → ∀ x, σ x ∈ NX q) ∧ boundary t = ⇑(bq q) ∧ ∀ σ, ∃ z : ℤ, t σ = z := by
    intro q
    obtain ⟨t, a, b, c, d⟩ := (cn q).esc (v := ⇑(bq q)) (fin_lf _) (fun τ hτ => by
      rw [← b1] at hτ
      obtain ⟨σ, i, h2, h3⟩ := bdry_sup hτ
      intro x
      rw [← h2]; exact N1 q σ h3 _) (by rw [← b1]; exact bdry_bdry (l1 q))
    exact ⟨t, a, b, c, d (Zbq q)⟩
  choose t0 l0 N0 b0 z0 using h0
  set a : Fin 6 → ℝ := fun q => (sQ q : ℝ)
  set u1 : Chain XX 3 := ∑ q, a q • t1 q with hu1
  set u0' : Chain XX 3 := ∑ q, a q • t0 q with hu0
  have L1 := lin a t1 l1 Finset.univ
  have L0 := lin a t0 l0 Finset.univ
  have hB : ∀ t : Fin 6 → Chain XX 3, (∀ q, boundary (t q) = ⇑(bq q)) → ∑ q, a q • boundary (t q) = ⇑(bd XX 2 YC.u0) := by
    intro t ht
    rw [bd_u]
    funext σ
    rw [Finset.sum_apply, Finsupp.finset_sum_apply]
    exact Finset.sum_congr rfl fun q _ => by rw [ht]; rfl
  have B1 : boundary u1 = ⇑(bd XX 2 YC.u0) := L1.2.trans (hB t1 b1)
  have B0 : boundary u0' = ⇑(bd XX 2 YC.u0) := L0.2.trans (hB t0 b0)
  have n1 : ∀ σ, u1 σ ≠ 0 → YC.nn σ := fun σ h => by obtain ⟨q, hq⟩ := lin_ne h; exact ⟨q, N1 q σ hq⟩
  have n0 : ∀ σ, u0' σ ≠ 0 → YC.nn σ := fun σ h => by obtain ⟨q, hq⟩ := lin_ne h; exact ⟨q, N0 q σ hq⟩
  have Z0 : ∀ σ, ∃ z : ℤ, u0' σ = z := fun σ => by
    choose k hk using fun q => z0 q σ
    refine ⟨∑ q, sQ q * k q, ?_⟩
    rw [hu0, Finset.sum_apply]; push_cast
    exact Finset.sum_congr rfl fun q _ => by rw [Pi.smul_apply, hk, smul_eq_mul]
  let U : Chain XX 3 := ⇑YC.u0
  have lu : IsLocallyFinite U := fin_lf _
  refine ⟨U - u0', U - u1, YC.fund (0,0) core_cpt (fun σ h => hout σ h) hnull L0.1 n0 B0 Z0, lf_sub lu L1.1, ?_, ?_⟩
  · have e : (U - u1) - (U - u0') = u0' - u1 := by abel
    rw [e]
    refine hnull _ (lf_sub L0.1 L1.1) (fun σ h => ?_) (by rw [bdry_sub L0.1 L1.1, B0, B1, sub_self])
    by_cases h' : u0' σ = 0
    · exact n1 σ fun h2 => h (by rw [Pi.sub_apply, h', h2, sub_self])
    · exact n0 σ h'
  · have s2 : Summable fun σ => |u1 σ| := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun σ => ?_) (summable_sum fun q (_ : q ∈ Finset.univ) => (s1 q).mul_left |a q|)
      rw [hu1, Finset.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    have s3 : Summable fun σ => |U σ| := summable_of_finite_support (YC.u0.finite_support.subset fun σ h h0 => h (by change |YC.u0 σ| = 0; rw [h0, abs_zero]))
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun σ => ?_) (s3.add s2)
    exact abs_sub _ _
end Y
end
end Tor
end

/-! ### Part: Tos -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Ts

abbrev E8 := Fin 4 → ℝ × ℝ
/-- the torus as a product of four squares -/
def XT : Set E8 := {x | ∀ i, |(x i).1| + |(x i).2| = 1}
abbrev VT := Lex (Fin 4 → Fin 4)
abbrev IT := (Fin 4 → Bool) × (Fin 4 → Bool) × Equiv.Perm (Fin 4)

def sb (b : Bool) : ℝ := if b then -1 else 1
lemma sb_sq (b) : sb b = 1 ∨ sb b = -1 := by cases b <;> simp [sb]
lemma sb_mul (b) : sb b * sb b = 1 := by cases b <;> simp [sb]
lemma sb_not (b) : sb (!b) = - sb b := by cases b <;> simp [sb]
lemma sb_abs {b} {a : ℝ} (h : 0 ≤ sb b * a) : |a| = sb b * a := by
  rcases sb_sq b with e | e <;> rw [e] at h ⊢
  · rw [one_mul] at h ⊢; exact abs_of_nonneg h
  · rw [abs_of_nonpos (by linarith)]; ring
lemma sb_ex (a : ℝ) : ∃ b, 0 ≤ sb b * a := by
  rcases le_total 0 a with h | h
  · exact ⟨false, by simpa [sb] using h⟩
  · exact ⟨true, by simpa [sb] using h⟩
lemma sb_eq {b b' : Bool} {a : ℝ} (ha : a ≠ 0) (h : 0 ≤ sb b * a) (h' : 0 ≤ sb b' * a) : b = b' := by
  by_contra hn
  have : b' = !b := by cases b <;> cases b' <;> simp_all
  rw [this, sb_not] at h'
  have h0 : sb b * a = 0 := by linarith
  rcases mul_eq_zero.mp h0 with h1 | h1
  · rcases sb_sq b with e | e <;> rw [e] at h1 <;> norm_num at h1
  · exact ha h1

/-- vertices of the square: two lower ones on the first axis, two upper ones on the second -/
def lo (b : Bool) : Fin 4 := if b then 1 else 0
def hi (b : Bool) : Fin 4 := if b then 3 else 2
def vx : Fin 4 → ℝ × ℝ := ![(1,0), (-1,0), (0,1), (0,-1)]
lemma vx_lo (b) : vx (lo b) = (sb b, 0) := by cases b <;> simp [vx, lo, sb]
lemma vx_hi (b) : vx (hi b) = (0, sb b) := by cases b <;> simp [vx, hi, sb]
lemma lo_inj : ∀ b b', lo b = lo b' → b = b' := by decide
lemma hi_inj : ∀ b b', hi b = hi b' → b = b' := by decide
lemma lo_hi : ∀ b b', lo b < hi b' := by decide

def ti (i : IT) (l : Fin 5) : VT := toLex fun j => if (i.2.2.symm j).val < l.val then hi (i.2.1 j) else lo (i.1 j)
def CT (i : IT) : Set E8 := {x | (∀ j, 0 ≤ sb (i.1 j) * (x j).1 ∧ 0 ≤ sb (i.2.1 j) * (x j).2 ∧ sb (i.1 j) * (x j).1 + sb (i.2.1 j) * (x j).2 = 1) ∧
  ∀ k k', k ≤ k' → sb (i.2.1 (i.2.2 k')) * (x (i.2.2 k')).2 ≤ sb (i.2.1 (i.2.2 k)) * (x (i.2.2 k)).2}
def sT (i : IT) : ℝ := (∏ j, sb (i.1 j) * sb (i.2.1 j)) * ((Equiv.Perm.sign i.2.2 : ℤ) : ℝ)
def pT (v : VT) : E8 := fun j => vx (ofLex v j)

lemma ti_at (i : IT) (l : Fin 5) (j) : ofLex (ti i l) j = if (i.2.2.symm j).val < l.val then hi (i.2.1 j) else lo (i.1 j) := rfl

lemma ti_eq {i i' : IT} {l l' : Fin 5} (h : ti i' l' = ti i l) (j) : ((i'.2.2.symm j).val < l'.val ↔ (i.2.2.symm j).val < l.val) ∧
    ((i.2.2.symm j).val < l.val → i'.2.1 j = i.2.1 j) ∧ (¬ (i.2.2.symm j).val < l.val → i'.1 j = i.1 j) := by
  have h1 : ofLex (ti i' l') j = ofLex (ti i l) j := by rw [h]
  rw [ti_at, ti_at] at h1
  by_cases a : (i'.2.2.symm j).val < l'.val <;> by_cases b : (i.2.2.symm j).val < l.val
  · rw [if_pos a, if_pos b] at h1; exact ⟨by tauto, fun _ => hi_inj _ _ h1, fun h => absurd b h⟩
  · rw [if_pos a, if_neg b] at h1; exact absurd h1.symm (lo_hi _ _).ne
  · rw [if_neg a, if_pos b] at h1; exact absurd h1 (lo_hi _ _).ne
  · rw [if_neg a, if_neg b] at h1; exact ⟨by tauto, fun h => absurd h b, fun _ => lo_inj _ _ h1⟩

/-- the number of upper coordinates determines the position -/
lemma ti_pos {i i' : IT} {l l' : Fin 5} (h : ti i' l' = ti i l) : l' = l := by
  have key : ∀ (π : Equiv.Perm (Fin 4)) (l : Fin 5), (Finset.univ.filter fun j => (π.symm j).val < l.val).card = l.val := by
    intro π l
    have : (Finset.univ.filter fun j => (π.symm j).val < l.val) = (Finset.univ.filter fun k : Fin 4 => k.val < l.val).map π.toEmbedding := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv]
    rw [this, Finset.card_map]
    exact (by decide : ∀ l : Fin 5, (Finset.univ.filter fun k : Fin 4 => k.val < l.val).card = l.val) l
  apply Fin.ext
  rw [← key i'.2.2 l', ← key i.2.2 l]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (ti_eq h j).1

lemma ti_mono (i : IT) : StrictMono (ti i) := by
  intro l l' hl
  refine lt_of_le_of_ne ?_ fun h => hl.ne (ti_pos h)
  refine Pi.toLex_monotone fun j => ?_
  by_cases a : (i.2.2.symm j).val < l.val
  · have b : (i.2.2.symm j).val < l'.val := a.trans hl
    simp only [if_pos a, if_pos b]; exact le_rfl
  · by_cases b : (i.2.2.symm j).val < l'.val
    · simp only [if_neg a, if_pos b]; exact (lo_hi _ _).le
    · simp only [if_neg a, if_neg b]; exact le_rfl

lemma low : ∀ s : Fin 4 → Bool, (∀ k k', k ≤ k' → s k' = true → s k = true) → ∃ l : Fin 5, ∀ k, s k = decide (k.val < l.val) := by decide +kernel
lemma perm_fix : ∀ (ρ : Equiv.Perm (Fin 4)) (k : Fin 5), (∀ l : Fin 5, l ≠ k → ∀ j, (ρ j).val < l.val ↔ j.val < l.val) →
    ρ = 1 ∨ ∃ h : 0 < k.val ∧ k.val < 4, ρ = Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, h.2⟩ := by decide +kernel

/-- the neighbour across a face -/
def nb (i : IT) (k : Fin 5) : IT :=
  if h : 0 < k.val ∧ k.val < 4 then (i.1, i.2.1, i.2.2 * Equiv.swap ⟨k.val - 1, by omega⟩ ⟨k.val, h.2⟩)
  else if k.val = 0 then (Function.update i.1 (i.2.2 0) (!i.1 (i.2.2 0)), i.2.1, i.2.2)
  else (i.1, Function.update i.2.1 (i.2.2 3) (!i.2.1 (i.2.2 3)), i.2.2)

lemma prod_upd (f : Fin 4 → Bool) (g : Fin 4 → ℝ) (j : Fin 4) : ∏ m, sb (Function.update f j (!f j) m) * g m = - ∏ m, sb (f m) * g m := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun m => sb (f m) * g m) (Finset.mem_univ j), Function.update_self, sb_not]
  rw [Finset.prod_congr rfl fun m hm => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]]
  ring

lemma sT_nb (i : IT) (k : Fin 5) : sT (nb i k) = - sT i := by
  obtain ⟨α, β, π⟩ := i
  rw [nb]
  split_ifs with h h0
  · have hne : (⟨k.val - 1, by omega⟩ : Fin 4) ≠ ⟨k.val, h.2⟩ := fun e => by have := congrArg Fin.val e; simp only at this; omega
    simp only [sT, map_mul, Equiv.Perm.sign_swap hne]; push_cast; ring
  · simp only [sT, prod_upd]; ring
  · simp only [sT]
    rw [Finset.prod_congr rfl fun m _ => mul_comm _ _, prod_upd, Finset.prod_congr rfl fun m _ => mul_comm _ _]; ring

lemma nb_ne (i : IT) (k : Fin 5) : nb i k ≠ i := fun h => by
  have h1 := sT_nb i k
  rw [h] at h1
  have h2 : sT i = 0 := by linarith
  rw [sT, mul_eq_zero, Finset.prod_eq_zero_iff] at h2
  rcases h2 with ⟨j, _, h2⟩ | h2
  · rcases sb_sq (i.1 j) with a | a <;> rcases sb_sq (i.2.1 j) with b | b <;> rw [a, b] at h2 <;> norm_num at h2
  · rcases Int.units_eq_one_or (Equiv.Perm.sign i.2.2) with a | a <;> rw [a] at h2 <;> norm_num at h2

lemma nb_face (i : IT) (k l : Fin 5) (hl : l ≠ k) : ti (nb i k) l = ti i l := by
  obtain ⟨α, β, π⟩ := i
  have hv : l.val ≠ k.val := fun h => hl (Fin.ext h)
  rw [nb]
  split_ifs with h h0
  · refine congrArg toLex (funext fun j => ?_)
    have : ((π * Equiv.swap (⟨k.val - 1, by omega⟩ : Fin 4) ⟨k.val, h.2⟩).symm j).val < l.val ↔ (π.symm j).val < l.val := by
      rw [show (π * Equiv.swap (⟨k.val - 1, by omega⟩ : Fin 4) ⟨k.val, h.2⟩).symm j = Equiv.swap (⟨k.val - 1, by omega⟩ : Fin 4) ⟨k.val, h.2⟩ (π.symm j) from rfl]
      generalize π.symm j = m
      rw [Equiv.swap_apply_def]
      split_ifs with h1 h2
      · subst h1; simp only; omega
      · subst h2; simp only; omega
      · rfl
    simp only [this]
  · refine congrArg toLex (funext fun j => ?_)
    simp only
    by_cases hj : j = π 0
    · subst hj
      have : (π.symm (π 0)).val < l.val := by rw [Equiv.symm_apply_apply]; simp only [Fin.val_zero]; omega
      rw [if_pos this, if_pos this]
    · rw [Function.update_of_ne hj]
  · refine congrArg toLex (funext fun j => ?_)
    simp only
    by_cases hj : j = π 3
    · subst hj
      have : ¬ (π.symm (π 3)).val < l.val := by rw [Equiv.symm_apply_apply]; have := l.2; have := k.2; change ¬ 3 < l.val; omega
      rw [if_neg this, if_neg this]
    · rw [Function.update_of_ne hj]

lemma bneq {a b : Bool} (h : a ≠ b) : a = !b := by cases a <;> cases b <;> simp_all

lemma nb_uniq (i i' : IT) (k : Fin 5) (h : ∀ l, l ≠ k → ti i' l = ti i l) : i' = i ∨ i' = nb i k := by
  obtain ⟨α, β, π⟩ := i
  obtain ⟨α', β', π'⟩ := i'
  have hp := perm_fix (π'⁻¹ * π) k fun l hl j => by
    have := (ti_eq (h l hl) (π j)).1
    simp only [Equiv.symm_apply_apply] at this; exact this
  have h4 : k.val ≠ 4 → β' = β := fun hk => funext fun j => by
    refine (ti_eq (h 4 fun e => hk (by rw [← e]; rfl)) j).2.1 (π.symm j).2
  have h0 : k.val ≠ 0 → α' = α := fun hk => funext fun j => by
    refine (ti_eq (h 0 fun e => hk (by rw [← e]; rfl)) j).2.2 (Nat.not_lt_zero _)
  rw [nb]
  split_ifs with hk hk0
  · rw [h4 (by omega), h0 (by omega)]
    rcases hp with hp | ⟨_, hp⟩
    · left; rw [inv_mul_eq_one.mp hp]
    · right
      have h5 : π' = π * (π'⁻¹ * π)⁻¹ := by group
      rw [h5, hp, Equiv.swap_inv]
  · have e : π' = π := by
      rcases hp with hp | ⟨hk', _⟩
      · exact inv_mul_eq_one.mp hp
      · exact absurd hk' hk
    rw [h4 (by omega), e]
    have h6 : ∀ j, j ≠ π 0 → α' j = α j := fun j hj => by
      refine (ti_eq (h 1 fun e => by rw [← e] at hk0; exact one_ne_zero hk0) j).2.2 fun h7 => hj ?_
      have h8 : π.symm j = 0 := Fin.ext (by simpa using h7)
      rw [← h8, Equiv.apply_symm_apply]
    by_cases h7 : α' (π 0) = α (π 0)
    · left; congr 1; funext j
      by_cases hj : j = π 0
      · rw [hj, h7]
      · exact h6 j hj
    · right; congr 1; funext j
      by_cases hj : j = π 0
      · rw [hj, Function.update_self]; exact bneq h7
      · rw [Function.update_of_ne hj]; exact h6 j hj
  · have hk4 : k.val = 4 := by have := k.2; omega
    have e : π' = π := by
      rcases hp with hp | ⟨hk', _⟩
      · exact inv_mul_eq_one.mp hp
      · exact absurd hk' hk
    rw [h0 hk0, e]
    have h6 : ∀ j, j ≠ π 3 → β' j = β j := fun j hj => by
      refine (ti_eq (h 3 fun e => by rw [← e] at hk4; norm_num at hk4) j).2.1 ?_
      have h8 : π.symm j ≠ 3 := fun h8 => hj (by rw [← h8, Equiv.apply_symm_apply])
      have h9 : (π.symm j).val ≠ 3 := fun h9 => h8 (Fin.ext h9)
      have := (π.symm j).2
      change (π.symm j).val < 3; omega
    by_cases h7 : β' (π 3) = β (π 3)
    · left; congr 2; funext j
      by_cases hj : j = π 3
      · rw [hj, h7]
      · exact h6 j hj
    · right; congr 2; funext j
      by_cases hj : j = π 3
      · rw [hj, Function.update_self]; exact bneq h7
      · rw [Function.update_of_ne hj]; exact h6 j hj

end Ts
end
end Tor
end

/-! ### Part: Tcx -/
section
namespace Tor
open Finset OMA.S_mo_69819 Filter
noncomputable section
namespace Ts

lemma k1 (i : Fin 4) : Continuous fun x : XT => ((x : E8) i).1 := continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)
lemma k2 (i : Fin 4) : Continuous fun x : XT => ((x : E8) i).2 := continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val)

lemma CT_sub (i) : CT i ⊆ XT := fun x hx j => by
  obtain ⟨h1, h2, h3⟩ := hx.1 j
  rw [sb_abs h1, sb_abs h2, h3]

lemma CT_conv (i) : Convex ℝ (CT i) := by
  intro x hx y hy a b ha hb hab
  have c1 : ∀ i, ((a • x + b • y) i).1 = a * (x i).1 + b * (y i).1 := fun i => rfl
  have c2 : ∀ i, ((a • x + b • y) i).2 = a * (x i).2 + b * (y i).2 := fun i => rfl
  refine ⟨fun j => ?_, fun k k' h => ?_⟩
  · obtain ⟨x1, x2, x3⟩ := hx.1 j
    obtain ⟨y1, y2, y3⟩ := hy.1 j
    rw [c1, c2]
    refine ⟨?_, ?_, by linear_combination a * x3 + b * y3 + hab⟩
    · have := add_nonneg (mul_nonneg ha x1) (mul_nonneg hb y1); linarith
    · have := add_nonneg (mul_nonneg ha x2) (mul_nonneg hb y2); linarith
  · have := add_le_add (mul_le_mul_of_nonneg_left (hx.2 k k' h) ha) (mul_le_mul_of_nonneg_left (hy.2 k k' h) hb)
    rw [c2, c2]; linarith

lemma CT_closed (i) : IsClosed ((↑) ⁻¹' CT i : Set XT) := by
  refine IsClosed.and (p₁ := fun x : XT => ∀ j, 0 ≤ sb (i.1 j) * ((x:E8) j).1 ∧ 0 ≤ sb (i.2.1 j) * ((x:E8) j).2 ∧ sb (i.1 j) * ((x:E8) j).1 + sb (i.2.1 j) * ((x:E8) j).2 = 1) ?_ ?_
  · rw [Set.setOf_forall]
    refine isClosed_iInter fun j => IsClosed.and ?_ (IsClosed.and ?_ ?_)
    · exact isClosed_le continuous_const (continuous_const.mul (k1 j))
    · exact isClosed_le continuous_const (continuous_const.mul (k2 j))
    · exact isClosed_eq ((continuous_const.mul (k1 j)).add (continuous_const.mul (k2 j))) continuous_const
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun k' => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul (k2 _)) (continuous_const.mul (k2 _))

lemma CT_cover (x : E8) (hx : x ∈ XT) : ∃ i, x ∈ CT i := by
  choose α hα using fun j => sb_ex (x j).1
  choose β hβ using fun j => sb_ex (x j).2
  refine ⟨(α, β, Tuple.sort fun j => - |(x j).2|), fun j => ⟨hα j, hβ j, ?_⟩, fun k k' h => ?_⟩
  · rw [← sb_abs (hα j), ← sb_abs (hβ j)]; exact hx j
  · have := Tuple.monotone_sort (fun j => - |(x j).2|) h
    simp only [Function.comp] at this
    simp only
    rw [← sb_abs (hβ _), ← sb_abs (hβ _)]; linarith

lemma CT_vert (i : IT) (l : Fin 5) : pT (ti i l) ∈ CT i := by
  have h : ∀ j, pT (ti i l) j = if (i.2.2.symm j).val < l.val then (0, sb (i.2.1 j)) else (sb (i.1 j), 0) := fun j => by
    rw [pT, ti_at]; split_ifs
    · rw [vx_hi]
    · rw [vx_lo]
  refine ⟨fun j => ?_, fun k k' hk => ?_⟩
  · rw [h]; split_ifs <;> simp [sb_mul]
  · rw [h, h, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hk : k.val ≤ k'.val := hk
    split_ifs with h1 h2
    · simp [sb_mul]
    · omega
    · simp [sb_mul]
    · simp

lemma CT_star (x : E8) (_ : x ∈ XT) : ∃ v, ∀ i, x ∈ CT i → v ∈ Set.range (ti i) := by
  classical
  choose α hα using fun j => sb_ex (x j).1
  choose β hβ using fun j => sb_ex (x j).2
  refine ⟨toLex fun j => if (x j).1 = 0 then hi (β j) else lo (α j), fun i hi' => ?_⟩
  obtain ⟨h1, h2⟩ := hi'
  have hone : ∀ j, (x j).1 = 0 ↔ 1 ≤ sb (i.2.1 j) * (x j).2 := fun j => by
    obtain ⟨a, b, c⟩ := h1 j
    constructor
    · intro h; rw [h] at c; linarith
    · intro h
      have h3 : sb (i.1 j) * (x j).1 = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · rcases sb_sq (i.1 j) with e | e <;> rw [e] at h4 <;> norm_num at h4
      · exact h4
  obtain ⟨l, hl⟩ := low (fun k => decide ((x (i.2.2 k)).1 = 0)) fun k k' hk h => by
    rw [decide_eq_true_iff] at h ⊢
    exact (hone _).mpr (((hone _).mp h).trans (h2 k k' hk))
  refine ⟨l, congrArg toLex (funext fun j => ?_)⟩
  have h3 := hl (i.2.2.symm j)
  rw [Equiv.apply_symm_apply, decide_eq_decide] at h3
  obtain ⟨a, b, c⟩ := h1 j
  by_cases h4 : (x j).1 = 0
  · rw [if_pos h4, if_pos (h3.mp h4)]
    congr 1
    refine sb_eq (a := (x j).2) (fun h0 => ?_) b (hβ j)
    rw [h4, h0] at c; norm_num at c
  · rw [if_neg h4, if_neg fun h => h4 (h3.mpr h)]
    congr 1
    exact sb_eq h4 a (hα j)

lemma ti_inj : Function.Injective ti := by
  intro i i' h
  have hl : ∀ l, ti i l = ti i' l := fun l => congrFun h l
  rcases nb_uniq i' i 0 fun l _ => hl l with h1 | h1
  · exact h1
  · rcases nb_uniq i' i 4 fun l _ => hl l with h2 | h2
    · exact h2
    · rw [h1] at h2
      obtain ⟨α, β, π⟩ := i'
      have h3 : Function.update α (π 0) (!α (π 0)) = α := congrArg Prod.fst h2
      have := congrFun h3 (π 0)
      rw [Function.update_self] at this
      cases h : α (π 0) <;> rw [h] at this <;> simp at this

lemma sT_sq (i : IT) : sT i = 1 ∨ sT i = -1 := by
  have h1 : ∀ S : Finset (Fin 4), (∏ j ∈ S, sb (i.1 j) * sb (i.2.1 j)) = 1 ∨ (∏ j ∈ S, sb (i.1 j) * sb (i.2.1 j)) = -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj]
      rcases sb_sq (i.1 j) with a | a <;> rcases sb_sq (i.2.1 j) with b | b <;> rcases ih with c | c <;> rw [a, b, c] <;> norm_num
  rw [sT]
  rcases h1 Finset.univ with a | a <;> rcases Int.units_eq_one_or (Equiv.Perm.sign i.2.2) with b | b <;> rw [a, b] <;> norm_num

lemma face_iff (i i' : IT) (k k' : Fin 5) (h : ti i' ∘ k'.succAbove = ti i ∘ k.succAbove) : k' = k ∧ ∀ l, l ≠ k → ti i' l = ti i l := by
  have h1 : ∀ m, k'.succAbove m = k.succAbove m := fun m => ti_pos (congrFun h m)
  have h2 : k' = k := Fin.succAbove_left_injective (funext h1)
  subst h2
  refine ⟨rfl, fun l hl => ?_⟩
  obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hl
  exact congrFun h m

lemma upd_all {M : Type} (h : (Fin 4 → Bool) → M) (hf : ∀ α j, h (Function.update α j (!α j)) = h α) (α α' : Fin 4 → Bool) : h α = h α' := by
  have h1 : ∀ α j b, h (Function.update α j b) = h α := fun α j b => by
    by_cases e : b = α j
    · rw [e, Function.update_eq_self]
    · rw [bneq e, hf]
  have h2 : ∀ S : Finset (Fin 4), h (fun j => if j ∈ S then α' j else α j) = h α := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [← ih, ← h1 (fun m => if m ∈ S then α' m else α m) j (α' j)]
      congr 1; funext m
      by_cases e : m = j
      · subst e; simp
      · rw [Function.update_of_ne e]; simp [e]
  rw [← h2 Finset.univ]; simp

lemma conn (g : IT → ℝ) (hg : ∀ i k, g (nb i k) = g i) (i i' : IT) : g i = g i' := by
  have h1 : ∀ α β (π : Equiv.Perm (Fin 4)), ∀ σ ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ), g (α, β, π * σ) = g (α, β, π) := by
    intro α β π σ hσ
    induction hσ using Submonoid.closure_induction generalizing π with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have := hg (α, β, π) m.succ.castSucc
      rw [nb, dif_pos ⟨by simp, by have := m.2; simp only [Fin.val_castSucc, Fin.val_succ]; omega⟩] at this
      exact this
    | one => rw [mul_one]
    | mul x y _ _ hx hy => rw [← mul_assoc, hy, hx]
  have h2 : ∀ α β π, g (α, β, π) = g (α, β, 1) := fun α β π => by
    have := h1 α β 1 π (by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial)
    rwa [one_mul] at this
  have h3 : ∀ α α' β, g (α, β, 1) = g (α', β, 1) := fun α α' β => by
    refine upd_all (fun α => g (α, β, 1)) (fun α j => ?_) α α'
    have := hg (α, β, Equiv.swap 0 j) 0
    rw [nb, dif_neg (by simp), if_pos (by simp)] at this
    simp only [Equiv.swap_apply_left] at this
    rw [h2, h2 α] at this; exact this
  have h4 : ∀ α β β', g (α, β, 1) = g (α, β', 1) := fun α β β' => by
    refine upd_all (fun β => g (α, β, 1)) (fun β j => ?_) β β'
    have := hg (α, β, Equiv.swap 3 j) 4
    rw [nb, dif_neg (by decide), if_neg (by decide)] at this
    simp only [Equiv.swap_apply_left] at this
    rw [h2, h2 α β] at this; exact this
  obtain ⟨α, β, π⟩ := i
  obtain ⟨α', β', π'⟩ := i'
  rw [h2, h2 α', h3 α α', h4 α' β β']

instance : Finite VT := inferInstanceAs (Finite (Fin 4 → Fin 4))

/-- the triangulated torus; it has no ends -/
def TC : Cx E8 VT IT IT Empty 3 where
  X := XT
  p := pT
  C := CT
  W := fun i => Set.range (ti i)
  N := fun _ => ∅
  c := id
  τ := ti
  s := sT
  conv := CT_conv
  sub := CT_sub
  closed := CT_closed
  cover := CT_cover
  vert := by rintro i _ ⟨l, rfl⟩; exact CT_vert i l
  star := CT_star
  ends := fun q => q.elim
  kind := fun k => Or.inl ⟨k, rfl⟩
  rng := fun _ => rfl
  mono := ti_mono
  sq := sT_sq
  inj := ti_inj
  big := by rintro _ _ ⟨q, _⟩; exact q.elim
  fac := by
    intro i k
    refine Or.inr ⟨nb i k, k, fun h => nb_ne i k (congrArg Prod.fst h), funext fun l => nb_face i k _ (Fin.succAbove_ne k l), ?_, ?_⟩
    · rw [sT_nb]; ring
    · intro i'' k'' h
      obtain ⟨rfl, h2⟩ := face_iff i i'' k k'' h
      exact (nb_uniq i i'' k'' h2).imp (fun h => by rw [h]) fun h => by rw [h]
  conn := fun g hg i i' => conn g (fun i k => (hg i k (nb i k) k (funext fun l => nb_face i k _ (Fin.succAbove_ne k l)) (by rintro ⟨_, q, _⟩; exact q.elim)).symm) i i'

lemma XT_cpt : IsCompact XT := by
  have hc : IsClosed XT := by
    rw [XT, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq ((continuous_fst.comp (continuous_apply i)).abs.add (continuous_snd.comp (continuous_apply i)).abs) continuous_const
  refine (isCompact_univ_pi fun _ : Fin 4 => (isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset hc ?_
  intro x h1 i _
  have := h1 i
  exact ⟨abs_le.mp (by linarith [abs_nonneg (x i).2]), abs_le.mp (by linarith [abs_nonneg (x i).1])⟩

theorem fund : ∃ z : Chain XT 4, IsFundamental z := by
  haveI : CompactSpace XT := isCompact_iff_compactSpace.mp XT_cpt
  have hn : ∀ {m : ℕ} (σ : Simplex XT m), ¬ TC.nn σ := by rintro m σ ⟨q, _⟩; exact q.elim
  have hz : boundary (0 : Chain XT 4) = 0 := by funext τ; simp [boundary]
  refine ⟨_, TC.fund (default, default, 1) (C := (Set.univ : Set XT)) (isCompact_univ (X := XT)) (fun σ h => absurd ⟨Vt _ 0, trivial⟩ h) (fun y _ hs _ => ?_) (t := 0) (fun K _ => by simp)
    (fun σ h => absurd rfl h) ?_ (fun σ => ⟨0, by simp⟩)⟩
  · have : y = 0 := funext fun σ => by_contra fun h => hn σ (hs σ h)
    rw [this]
    exact ⟨0, fun K _ => by simp, by funext τ; simp [boundary]⟩
  · refine hz.trans ?_
    funext σ
    by_contra h
    exact hn σ (Su_iff.mp TC.bd_u0 σ fun h0 => h h0.symm)

end Ts
end
end Tor
end

/-! ### Part: Mor1 -/
section
namespace Tor
open OMA.S_mo_69819
open scoped Manifold ContDiff
noncomputable section
namespace Mo

abbrev LT : AddSubgroup (Fin 4 → ℝ) := AddSubgroup.pi Set.univ (fun _ : Fin 4 => AddSubgroup.zmultiples (1 : ℝ))
abbrev TT := (Fin 4 → ℝ) ⧸ LT

/-- the covering -/
def P (y : E4) : TT := QuotientAddGroup.mk (fun i => y i)

lemma coe_cont : Continuous fun y : E4 => (fun i => y i : Fin 4 → ℝ) := PiLp.continuous_ofLp 2 _
lemma P_cont : Continuous P := QuotientAddGroup.continuous_mk.comp coe_cont
lemma P_open : IsOpenMap P :=
  (QuotientAddGroup.isOpenMap_coe (N := LT)).comp (EuclideanSpace.equiv (Fin 4) ℝ).toHomeomorph.isOpenMap
lemma P_surj : Function.Surjective P := fun p => by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective p
  exact ⟨WithLp.toLp 2 y, rfl⟩
lemma P_eq {y z : E4} : P y = P z ↔ ∀ i, ∃ n : ℤ, z i = y i + n := by
  rw [P, P, QuotientAddGroup.eq, AddSubgroup.mem_pi]
  refine forall_congr' fun i => ?_
  simp only [Set.mem_univ, true_imp_iff, AddSubgroup.mem_zmultiples_iff, Pi.add_apply, Pi.neg_apply]
  exact exists_congr fun n => by
    rw [zsmul_eq_mul, mul_one]; constructor <;> intro h <;> linarith

lemma cont_i (i : Fin 4) : Continuous fun y : E4 => y i := (continuous_apply i).comp coe_cont

def Wb (c : E4) : Set E4 := {y | ∀ i, |y i - c i| < 1/2}
lemma Wb_open (c) : IsOpen (Wb c) := by
  rw [Wb, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt ((cont_i i).sub continuous_const).abs continuous_const
lemma Wb_self (c) : c ∈ Wb c := fun i => by rw [sub_self, abs_zero]; norm_num
lemma int_zero {n : ℤ} (h : |(n:ℝ)| < 1) : n = 0 := by
  have : |n| < 1 := by exact_mod_cast h
  exact Int.abs_lt_one_iff.mp this
lemma Wb_inj (c) : Set.InjOn P (Wb c) := by
  intro y hy z hz h
  ext i
  obtain ⟨n, hn⟩ := P_eq.mp h i
  have h1 := abs_lt.mp (hy i); have h2 := abs_lt.mp (hz i)
  have : n = 0 := int_zero (by rw [abs_lt]; constructor <;> linarith)
  rw [hn, this]; simp

/-- the covering near a point, as a chart -/
def ec (c : E4) : OpenPartialHomeomorph E4 TT :=
  OpenPartialHomeomorph.ofContinuousOpen ((Wb_inj c).toPartialEquiv P (Wb c)) P_cont.continuousOn P_open (Wb_open c)
lemma ec_coe (c y) : ec c y = P y := rfl
lemma ec_src (c) : (ec c).source = Wb c := rfl
lemma ec_mem (c) : P c ∈ (ec c).target := (ec c).map_source (Wb_self c)
lemma ec_symm (c) : (ec c).symm (P c) = c := (ec c).left_inv (Wb_self c)
lemma ec_P {c : E4} {p : TT} (h : p ∈ (ec c).target) : P ((ec c).symm p) = p := (ec c).right_inv h

def sec (p : TT) : E4 := Function.surjInv P_surj p
lemma P_sec (p) : P (sec p) = p := Function.surjInv_eq P_surj p

instance cT : ChartedSpace E4 TT where
  atlas := Set.range fun c => (ec c).symm
  chartAt p := (ec (sec p)).symm
  mem_chart_source p := by
    have := ec_mem (sec p); rw [P_sec] at this; exact this
  chart_mem_atlas p := ⟨_, rfl⟩

lemma mem_g {g : OpenPartialHomeomorph E4 E4} (h : ContDiffOn ℝ ∞ g g.source) (h' : ContDiffOn ℝ ∞ g.symm g.target) :
    g ∈ contDiffGroupoid ∞ (𝓡 4) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  refine ⟨h.mono fun x hx => hx.1, h'.mono fun x hx => hx.1⟩

/-- two lifts differ by a locally constant vector -/
lemma lift_smooth {U : Set E4} (hU : IsOpen U) {g : E4 → E4} (hg : ContinuousOn g U) (h : ∀ y ∈ U, P (g y) = P y) : ContDiffOn ℝ ∞ g U := by
  intro y hy
  have hv : ContinuousAt (fun z => g z - z) y := (hg.continuousAt (hU.mem_nhds hy)).sub continuousAt_id
  have h1 : ∀ᶠ z in nhds y, ∀ i, |(g z - z) i - (g y - y) i| < 1 := by
    rw [Filter.eventually_all]
    intro i
    have : ContinuousAt (fun z => |(g z - z) i - (g y - y) i|) y := (((cont_i i).continuousAt.comp hv).sub continuousAt_const).abs
    refine this.eventually_lt continuousAt_const ?_
    simp
  refine ContDiffAt.contDiffWithinAt ?_
  refine (contDiffAt_id.add (contDiffAt_const (c := g y - y))).congr_of_eventuallyEq ?_
  filter_upwards [h1, hU.mem_nhds hy] with z hz hzU
  ext i
  obtain ⟨n, hn⟩ := P_eq.mp (h z hzU) i
  obtain ⟨m, hm⟩ := P_eq.mp (h y hy) i
  have h2 := hz i
  simp only [PiLp.sub_apply] at h2
  have : n - m = 0 := int_zero (by push_cast; rw [abs_lt] at h2 ⊢; constructor <;> linarith)
  have h3 : (n:ℝ) = m := by exact_mod_cast sub_eq_zero.mp this
  simp only [PiLp.add_apply, PiLp.sub_apply, id]
  linarith

lemma tr_g (c d : E4) : (ec c) ≫ₕ (ec d).symm ∈ contDiffGroupoid ∞ (𝓡 4) := by
  have key : ∀ c d : E4, ContDiffOn ℝ ∞ ((ec c) ≫ₕ (ec d).symm) ((ec c) ≫ₕ (ec d).symm).source := fun c d =>
    lift_smooth ((ec c) ≫ₕ (ec d).symm).open_source ((ec c) ≫ₕ (ec d).symm).continuousOn fun y hy => by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact ec_P hy.2
  exact mem_g (key c d) (key d c)

instance mT : IsManifold (𝓡 4) ∞ TT where
  compatible := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    exact tr_g c d

lemma ec_max (c) : (ec c).symm ∈ IsManifold.maximalAtlas (𝓡 4) ∞ TT := IsManifold.subset_maximalAtlas ⟨c, rfl⟩

lemma P_smooth : ContMDiff (𝓡 4) (𝓡 4) ∞ P := fun y =>
  (contMDiffOn_symm_of_mem_maximalAtlas (ec_max y)).contMDiffAt ((Wb_open y).mem_nhds (Wb_self y))

/-- functions on the torus with a smooth lift -/
lemma desc_smooth {f : TT → ℝ} {F : E4 → ℝ} (h : ∀ y, f (P y) = F y) (hF : ContDiff ℝ ∞ F) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f := by
  intro p
  obtain ⟨c, rfl⟩ := P_surj p
  have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ec c).symm (P c) :=
    (contMDiffOn_of_mem_maximalAtlas (ec_max c)).contMDiffAt ((ec c).open_target.mem_nhds (ec_mem c))
  refine (hF.contMDiff.contMDiffAt.comp (P c) h1).congr_of_eventuallyEq ?_
  filter_upwards [(ec c).open_target.mem_nhds (ec_mem c)] with q hq
  rw [Function.comp, ← h, ec_P hq]

lemma desc_crit {f : TT → ℝ} {F : E4 → ℝ} (h : ∀ y, f (P y) = F y) (hF : ContDiff ℝ ∞ F) (c : E4) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) f (P c) = 0 ↔ fderiv ℝ F c = 0 := by
  have hf := desc_smooth h hF
  have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (ec c).symm (P c) :=
    (contMDiffOn_of_mem_maximalAtlas (ec_max c)).contMDiffAt ((ec c).open_target.mem_nhds (ec_mem c))
  constructor
  · intro h0
    have e : F = f ∘ P := funext fun y => (h y).symm
    rw [← mfderiv_eq_fderiv, e, mfderiv_comp c ((hf _).mdifferentiableAt (by simp)) ((P_smooth _).mdifferentiableAt (by simp)), h0]
    exact ContinuousLinearMap.zero_comp _
  · intro h0
    have e : f =ᶠ[nhds (P c)] F ∘ (ec c).symm := by
      filter_upwards [(ec c).open_target.mem_nhds (ec_mem c)] with q hq
      rw [Function.comp, ← h, ec_P hq]
    rw [e.mfderiv_eq, mfderiv_comp (P c) ((hF.contMDiff _).mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ec_symm, h0]
    exact ContinuousLinearMap.zero_comp _

lemma trans_max (c : E4) {S : OpenPartialHomeomorph E4 E4} (hS : S ∈ contDiffGroupoid ∞ (𝓡 4)) :
    (ec c).symm ≫ₕ S ∈ IsManifold.maximalAtlas (𝓡 4) ∞ TT := by
  rw [IsManifold.maximalAtlas, mem_maximalAtlas_iff]
  rintro _ ⟨d, rfl⟩
  constructor
  · have := (contDiffGroupoid ∞ (𝓡 4)).trans ((contDiffGroupoid ∞ (𝓡 4)).symm hS) (tr_g c d)
    rw [← OpenPartialHomeomorph.trans_assoc] at this
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]; exact this
  · have := (contDiffGroupoid ∞ (𝓡 4)).trans (tr_g d c) hS
    rw [OpenPartialHomeomorph.trans_assoc] at this; exact this

end Mo
end
end Tor
end

/-! ### Part: Mor2 -/
section
namespace Tor
open OMA.S_mo_69819
open scoped Manifold ContDiff
noncomputable section
namespace Mo

def F (y : E4) : ℝ := ∑ i, Real.sin (Real.pi * y i)^2
def ff (p : TT) : ℝ := F (sec p)

lemma sin_sq_int (a : ℝ) (n : ℤ) : Real.sin (Real.pi * (a + n))^2 = Real.sin (Real.pi * a)^2 := by
  rw [show Real.pi * (a + n) = Real.pi * a + n * Real.pi by ring, Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul]
  norm_num

lemma ff_P (y) : ff (P y) = F y := by
  rw [ff, F, F]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨n, hn⟩ := P_eq.mp (P_sec (P y)).symm i
  rw [hn, sin_sq_int]

lemma sm_i (i : Fin 4) : ContDiff ℝ ∞ fun y : E4 => y i := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
lemma F_smooth : ContDiff ℝ ∞ F := ContDiff.sum fun i _ => ((Real.contDiff_sin.comp (contDiff_const.mul (sm_i i))).pow 2)

lemma F_crit (c : E4) : fderiv ℝ F c = 0 ↔ ∀ i, Real.sin (Real.pi * c i) * Real.cos (Real.pi * c i) = 0 := by
  have h : HasFDerivAt F (∑ i, (2 * Real.pi * (Real.sin (Real.pi * c i) * Real.cos (Real.pi * c i))) • (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ)) c := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h1 : HasFDerivAt (fun y : E4 => y i) (EuclideanSpace.proj (𝕜 := ℝ) i : E4 →L[ℝ] ℝ) c := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t)^2) (2 * Real.pi * (Real.sin (Real.pi * c i) * Real.cos (Real.pi * c i))) (c i) := by
      have := (((hasDerivAt_id (c i)).const_mul Real.pi).sin).pow 2
      refine HasDerivAt.congr_deriv this ?_
      simp only [id, mul_one, Nat.cast_ofNat]; ring
    exact h2.comp_hasFDerivAt c h1
  rw [h.fderiv]
  constructor
  · intro h0 i
    have h1 := congrArg (fun L : E4 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h0
    simp [EuclideanSpace.single_apply] at h1
    exact mul_eq_zero.mpr h1
  · intro h0
    exact Finset.sum_eq_zero fun i _ => by rw [h0 i, mul_zero, zero_smul]

lemma ff_crit (c : E4) : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) ff (P c) = 0 ↔ ∀ i, Real.sin (Real.pi * c i) * Real.cos (Real.pi * c i) = 0 :=
  (desc_crit ff_P F_smooth c).trans (F_crit c)

lemma arc_lt {w : ℝ} (h : |w| < 1) : |Real.arcsin w| < Real.pi / 2 := by
  rw [abs_lt] at h ⊢
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr h.1, Real.arcsin_lt_pi_div_two.mpr h.2⟩

/-- sine coordinates near a point, permuted -/
def Sn (c : E4) (ρ : Equiv.Perm (Fin 4)) : OpenPartialHomeomorph E4 E4 where
  toFun z := WithLp.toLp 2 fun i => Real.sin (Real.pi * (z (ρ i) - c (ρ i)))
  invFun w := WithLp.toLp 2 fun j => c j + Real.arcsin (w (ρ.symm j)) / Real.pi
  source := Wb c
  target := {w | ∀ i, |w i| < 1}
  map_source' z hz i := by
    have hp := Real.pi_pos
    have h := abs_lt.mp (hz (ρ i))
    change |Real.sin (Real.pi * (z (ρ i) - c (ρ i)))| < 1
    rw [abs_lt]
    constructor
    · rw [show (-1:ℝ) = Real.sin (-(Real.pi/2)) by rw [Real.sin_neg, Real.sin_pi_div_two]]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two le_rfl (by nlinarith) (by nlinarith)
    · rw [← Real.sin_pi_div_two]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith) le_rfl (by nlinarith)
  map_target' w hw j := by
    have hp := Real.pi_pos
    change |c j + Real.arcsin (w (ρ.symm j)) / Real.pi - c j| < 1/2
    rw [add_sub_cancel_left, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith [arc_lt (hw (ρ.symm j))]
  left_inv' z hz := by
    have hp := Real.pi_pos
    ext j
    have h := abs_lt.mp (hz j)
    change c j + Real.arcsin (Real.sin (Real.pi * (z (ρ (ρ.symm j)) - c (ρ (ρ.symm j))))) / Real.pi = z j
    rw [Equiv.apply_symm_apply, Real.arcsin_sin (by nlinarith) (by nlinarith)]
    field_simp; ring
  right_inv' w hw := by
    have hp := Real.pi_pos
    ext i
    change Real.sin (Real.pi * (c (ρ i) + Real.arcsin (w (ρ.symm (ρ i))) / Real.pi - c (ρ i))) = w i
    have h := abs_lt.mp (hw i)
    rw [Equiv.symm_apply_apply, add_sub_cancel_left, mul_div_cancel₀ _ hp.ne', Real.sin_arcsin h.1.le h.2.le]
  open_source := Wb_open c
  open_target := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (cont_i i).abs continuous_const
  continuousOn_toFun := by
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    exact Real.continuous_sin.comp (continuous_const.mul ((cont_i _).sub continuous_const))
  continuousOn_invFun := by
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    exact continuous_const.add ((Real.continuous_arcsin.comp (cont_i _)).div_const _)

lemma Sn_g (c ρ) : Sn c ρ ∈ contDiffGroupoid ∞ (𝓡 4) := by
  refine mem_g ?_ ?_
  · refine ContDiff.contDiffOn ?_
    rw [contDiff_euclidean]
    exact fun i => Real.contDiff_sin.comp (contDiff_const.mul ((sm_i _).sub contDiff_const))
  · rw [contDiffOn_euclidean]
    intro j w hw
    have h := abs_lt.mp (hw (ρ.symm j))
    refine ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ Real.arcsin (w (ρ.symm j)) := Real.contDiffAt_arcsin h.1.ne' h.2.ne
    exact contDiffAt_const.add ((h1.comp w (sm_i (ρ.symm j)).contDiffAt).div_const _)

lemma srt : ∀ s : Fin 4 → Bool, ∃ ρ : Equiv.Perm (Fin 4), ∃ k : Fin 5, ∀ i, s (ρ i) = decide (i.val < k.val) := by decide +kernel
lemma cnt : ∀ k : Fin 5, ∑ i : Fin 4, (if i.val < k.val then (1:ℤ) else 0) = k.val := by decide

lemma sin_sq_add {a d : ℝ} (h : Real.sin a * Real.cos a = 0) : Real.sin (a + d)^2 = if Real.cos a = 0 then 1 - Real.sin d^2 else Real.sin d^2 := by
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq d
  rw [Real.sin_add]
  split_ifs with hc
  · rw [hc] at h1 ⊢; linear_combination (Real.cos d^2) * h1 + h2
  · have hs : Real.sin a = 0 := (mul_eq_zero.mp h).resolve_right hc
    rw [hs] at h1 ⊢; linear_combination (Real.sin d^2) * h1

theorem ff_morse : SelfIndexingMorse ff := by
  classical
  refine ⟨desc_smooth ff_P F_smooth, fun p hp => ?_⟩
  obtain ⟨c, rfl⟩ := P_surj p
  rw [ff_crit] at hp
  obtain ⟨ρ, k, hk⟩ := srt fun i => decide (Real.cos (Real.pi * c i) = 0)
  refine ⟨k, (ec c).symm ≫ₕ Sn c ρ, trans_max c (Sn_g c ρ), ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨ec_mem c, ?_⟩
    rw [Set.mem_preimage, ec_symm]; exact Wb_self c
  · rw [OpenPartialHomeomorph.trans_apply, ec_symm]
    ext i
    change Real.sin (Real.pi * (c (ρ i) - c (ρ i))) = 0
    simp
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    have hz : P ((ec c).symm x) = x := ec_P hx.1
    set z := (ec c).symm x with hzdef
    have hv : ∀ i, ((ec c).symm ≫ₕ Sn c ρ) x i = Real.sin (Real.pi * (z (ρ i) - c (ρ i))) := fun i => rfl
    conv_lhs => rw [← hz, ff_P, F, ← Equiv.sum_comp ρ]
    have hcnt : (k.val : ℝ) = ∑ i : Fin 4, (if i.val < k.val then (1:ℝ) else 0) := by
      have := congrArg (fun n : ℤ => (n:ℝ)) (cnt k)
      push_cast at this; exact this.symm
    rw [hcnt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hv, show Real.pi * z (ρ i) = Real.pi * c (ρ i) + Real.pi * (z (ρ i) - c (ρ i)) by ring, sin_sq_add (hp _)]
    have h1 := hk i
    rw [decide_eq_decide] at h1
    by_cases h2 : i.val < k.val
    · rw [if_pos (h1.mpr h2), if_pos h2, if_pos h2]; ring
    · rw [if_neg fun h => h2 (h1.mp h), if_neg h2, if_neg h2]; ring

end Mo
end
end Tor
end

/-! ### Part: Trn -/
section
namespace Tor
open OMA.S_mo_69819
noncomputable section
namespace Mo
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- simplices correspond under a homeomorphism -/
def sh (h : X ≃ₜ Y) (m : ℕ) : Simplex X m ≃ Simplex Y m where
  toFun σ := (h : C(X, Y)).comp σ
  invFun σ := (h.symm : C(Y, X)).comp σ
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

/-- transport of chains -/
def tr (h : X ≃ₜ Y) {m : ℕ} (c : Chain X m) : Chain Y m := fun σ => c ((sh h m).symm σ)

lemma sh_face (h : X ≃ₜ Y) {m : ℕ} (σ : Simplex X (m+1)) (i) : face (sh h _ σ) i = sh h _ (face σ i) := rfl

lemma tr_lf (h : X ≃ₜ Y) {m : ℕ} {c : Chain X m} (hc : IsLocallyFinite c) : IsLocallyFinite (tr h c) := by
  intro K hK
  refine ((hc (h ⁻¹' K) (h.isCompact_preimage.mpr hK)).image (sh h m)).subset ?_
  rintro σ ⟨h1, t, ht⟩
  refine ⟨(sh h m).symm σ, ⟨h1, t, ?_⟩, (sh h m).apply_symm_apply σ⟩
  change h (h.symm (σ t)) ∈ K
  rw [h.apply_symm_apply]; exact ht

lemma tr_bd (h : X ≃ₜ Y) {m : ℕ} (c : Chain X (m+1)) : boundary (tr h c) = tr h (boundary c) := by
  funext τ
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine (Equiv.tsum_eq ((sh h (m+1)).subtypeEquiv (p := fun σ => face σ i = (sh h m).symm τ) (q := fun σ => face σ i = τ) fun σ => ?_)
    (fun σ : {σ : Simplex Y (m+1) // face σ i = τ} => tr h c σ.val)).symm.trans ?_
  · rw [sh_face, Equiv.eq_symm_apply]
  · refine tsum_congr fun σ => ?_
    change c ((sh h _).symm (sh h _ σ.val)) = _
    rw [Equiv.symm_apply_apply]

lemma tr_symm (h : X ≃ₜ Y) {m : ℕ} (c : Chain Y m) : tr h (tr h.symm c) = c := by
  funext σ
  change c ((sh h m) ((sh h m).symm σ)) = _
  rw [Equiv.apply_symm_apply]

lemma tr_bdry (h : X ≃ₜ Y) {m : ℕ} {c : Chain X m} (hc : IsBoundary c) : IsBoundary (tr h c) := by
  obtain ⟨b, h1, h2⟩ := hc
  exact ⟨tr h b, tr_lf h h1, by rw [tr_bd, h2]⟩

lemma tr_int (h : X ≃ₜ Y) {m : ℕ} {c : Chain X (m+1)} (hc : IsIntegralCycle c) : IsIntegralCycle (tr h c) :=
  ⟨tr_lf h hc.1, by rw [tr_bd, hc.2.1]; rfl, fun σ => hc.2.2 _⟩

lemma tr_fund (h : X ≃ₜ Y) {m : ℕ} {z : Chain X (m+1)} (hz : IsFundamental z) : IsFundamental (tr h z) := by
  refine ⟨tr_int h hz.1, fun hb => hz.2.1 ?_, fun w hw => ?_⟩
  · have := tr_bdry h.symm hb
    rwa [show tr h.symm (tr h z) = z from tr_symm h.symm z] at this
  · obtain ⟨k, hk⟩ := hz.2.2 _ (tr_int h.symm hw)
    refine ⟨k, ?_⟩
    have := tr_bdry h hk
    have e : tr h (tr h.symm w - (k:ℝ) • z) = w - (k:ℝ) • tr h z := by
      funext σ
      have := congrFun (tr_symm h w) σ
      change tr h (tr h.symm w) σ - (k:ℝ) * _ = _
      rw [this]; rfl
    rwa [e] at this

lemma tr_sum (h : X ≃ₜ Y) {m : ℕ} {c : Chain X m} (hc : Summable fun σ => |c σ|) : Summable fun σ => |tr h c σ| :=
  (Equiv.summable_iff (sh h m).symm (f := fun σ => |c σ|)).mpr hc

end Mo
end
end Tor
end

/-! ### Part: Mor3 -/
section
namespace Tor
open OMA.S_mo_69819
open scoped Manifold ContDiff
noncomputable section
namespace Mo

/-- from the angle to the square `|a| + |b| = 1` -/
def cir (t : ℝ) : ℝ × ℝ := (- Real.cos t, Real.sin t * |Real.sin t| / (1 + |Real.cos t|))

lemma den (t : ℝ) : 0 < 1 + |Real.cos t| := by linarith [abs_nonneg (Real.cos t)]
lemma cir_cont : Continuous cir :=
  Real.continuous_cos.neg.prodMk ((Real.continuous_sin.mul Real.continuous_sin.abs).div (continuous_const.add Real.continuous_cos.abs) fun t => (den t).ne')
lemma cir_abs (t : ℝ) : |(cir t).1| + |(cir t).2| = 1 := by
  have h := den t
  have h1 := Real.sin_sq_add_cos_sq t
  simp only [cir]
  rw [abs_neg, abs_div, abs_of_pos h, abs_mul, abs_abs, abs_mul_abs_self]
  field_simp
  have := sq_abs (Real.cos t)
  nlinarith
lemma cir_ne (t : ℝ) : (cir t).2 ≠ 0 ↔ Real.sin t ≠ 0 := by
  have h := (den t).ne'
  simp [cir, h]
lemma sgn_inj {a b : ℝ} (h : a * |a| = b * |b|) : a = b := by
  rcases abs_cases a with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases b with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h3] at h <;> nlinarith
lemma cir_inj {s t : ℝ} (h : cir s = cir t) : Real.cos s = Real.cos t ∧ Real.sin s = Real.sin t := by
  have h1 : Real.cos s = Real.cos t := neg_injective (congrArg Prod.fst h)
  refine ⟨h1, sgn_inj ?_⟩
  have h2 : Real.sin s * |Real.sin s| / (1 + |Real.cos s|) = Real.sin t * |Real.sin t| / (1 + |Real.cos t|) := congrArg Prod.snd h
  rw [h1] at h2
  exact (div_left_inj' (den t).ne').mp h2
lemma cir_surj {a b : ℝ} (h : |a| + |b| = 1) : ∃ t, cir t = (a, b) := by
  have ha := abs_le.mp (show |a| ≤ 1 by linarith [abs_nonneg b])
  have hs : Real.sin (Real.arccos (-a)) = Real.sqrt (1 - a^2) := by rw [Real.sin_arccos]; congr 1; ring
  have hc : Real.cos (Real.arccos (-a)) = -a := Real.cos_arccos (by linarith) (by linarith)
  have h0 : 0 ≤ 1 - a^2 := by nlinarith
  have hd : (1 + |a|) ≠ 0 := by linarith [abs_nonneg a]
  have key : (1 - a^2) / (1 + |a|) = |b| := by
    rw [div_eq_iff hd]
    have := sq_abs a
    have e : |b| = 1 - |a| := by linarith
    rw [e]; nlinarith
  rcases abs_cases b with ⟨e, _⟩ | ⟨e, _⟩
  · refine ⟨Real.arccos (-a), Prod.ext ?_ ?_⟩
    · simp only [cir]; rw [hc, neg_neg]
    · simp only [cir]
      rw [hs, hc, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt h0, key, e]
  · refine ⟨- Real.arccos (-a), Prod.ext ?_ ?_⟩
    · simp only [cir]; rw [Real.cos_neg, hc, neg_neg]
    · simp only [cir]
      rw [Real.sin_neg, Real.cos_neg, hs, hc, abs_neg, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul, Real.mul_self_sqrt h0, neg_div, key, e, neg_neg]

lemma cir_per (a : ℝ) (n : ℤ) : cir (2 * Real.pi * (a + n)) = cir (2 * Real.pi * a) := by
  rw [show 2 * Real.pi * (a + n) = 2 * Real.pi * a + n * (2 * Real.pi) by ring, cir, cir, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

def Ph0 (y : E4) : Ts.XT := ⟨fun i => cir (2 * Real.pi * y i), fun _ => cir_abs _⟩
def Ph (p : TT) : Ts.XT := Ph0 (sec p)
lemma Ph_P (y) : Ph (P y) = Ph0 y := by
  apply Subtype.ext; funext i
  obtain ⟨n, hn⟩ := P_eq.mp (P_sec (P y)).symm i
  change cir (2 * Real.pi * sec (P y) i) = cir (2 * Real.pi * y i)
  rw [hn, cir_per]

lemma Ph_cont : Continuous Ph := by
  have hq : Topology.IsQuotientMap P := P_open.isQuotientMap P_cont P_surj
  rw [hq.continuous_iff, show Ph ∘ P = Ph0 from funext Ph_P]
  exact Continuous.subtype_mk (continuous_pi fun i => cir_cont.comp (continuous_const.mul (cont_i i))) _

lemma Ph_bij : Function.Bijective Ph := by
  constructor
  · intro p q h
    obtain ⟨y, rfl⟩ := P_surj p
    obtain ⟨z, rfl⟩ := P_surj q
    rw [Ph_P, Ph_P] at h
    refine P_eq.mpr fun i => ?_
    obtain ⟨h1, h2⟩ := cir_inj (congrFun (congrArg Subtype.val h) i)
    have h3 : Real.cos (2 * Real.pi * z i - 2 * Real.pi * y i) = 1 := by
      rw [Real.cos_sub, h1, h2]; have := Real.sin_sq_add_cos_sq (2 * Real.pi * z i); nlinarith
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp h3
    refine ⟨n, ?_⟩
    have hp : 2 * Real.pi ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    linear_combination -hn
  · rintro ⟨x, hx⟩
    choose t ht using fun i => cir_surj (hx i)
    refine ⟨P (WithLp.toLp 2 fun i => t i / (2 * Real.pi)), ?_⟩
    rw [Ph_P]
    apply Subtype.ext; funext i
    change cir (2 * Real.pi * (t i / (2 * Real.pi))) = x i
    rw [mul_div_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0), ht]

instance : CompactSpace TT := by
  have hc : IsCompact (Set.univ.pi fun _ : Fin 4 => Set.Icc (0:ℝ) 1) := isCompact_univ_pi fun _ => isCompact_Icc
  have h : ((fun y : Fin 4 → ℝ => (QuotientAddGroup.mk y : TT)) '' (Set.univ.pi fun _ : Fin 4 => Set.Icc (0:ℝ) 1)) = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨y, rfl⟩ := P_surj p
    refine ⟨fun i => Int.fract (y i), fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    change P (WithLp.toLp 2 fun i => Int.fract (y i)) = P y
    exact P_eq.mpr fun i => ⟨⌊y i⌋, (Int.fract_add_floor (y i)).symm⟩
  exact ⟨h ▸ hc.image QuotientAddGroup.continuous_mk⟩

/-- the torus is the product of four squares -/
def hT : TT ≃ₜ Ts.XT := Ph_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ph Ph_bij)
lemma hT_P (y) : hT (P y) = Ph0 y := Ph_P y

lemma lev_iff (p : TT) : p ∈ middleLevel ff ↔ (hT p : Ts.E8) ∈ Y.XX := by
  obtain ⟨y, rfl⟩ := P_surj p
  have h1 : P y ∈ middleLevel ff ↔ (F y = 2 ∧ ¬ ∀ i, Real.sin (Real.pi * y i) * Real.cos (Real.pi * y i) = 0) :=
    and_congr (by rw [ff_P]) (not_congr (ff_crit y))
  rw [hT_P, h1]
  have h2 : ∀ a : ℝ, Real.sin (2 * Real.pi * a) = 2 * (Real.sin (Real.pi * a) * Real.cos (Real.pi * a)) := fun a => by
    rw [mul_assoc, Real.sin_two_mul]; ring
  have h3 : ∀ a : ℝ, Real.sin (Real.pi * a)^2 = (1 + (cir (2 * Real.pi * a)).1) / 2 := fun a => by
    simp only [cir]; rw [mul_assoc, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (Real.pi * a)]
  have h4 : F y = 2 + ((cir (2 * Real.pi * y 0)).1 + (cir (2 * Real.pi * y 1)).1 + (cir (2 * Real.pi * y 2)).1 + (cir (2 * Real.pi * y 3)).1) / 2 := by
    rw [F, Fin.sum_univ_four, h3, h3, h3, h3]; ring
  rw [h4]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨fun i => cir_abs _, ?_, ?_⟩
    · change (cir (2 * Real.pi * y 0)).1 + (cir (2 * Real.pi * y 1)).1 + (cir (2 * Real.pi * y 2)).1 + (cir (2 * Real.pi * y 3)).1 = 0
      linarith
    · push Not at b
      obtain ⟨i, hi⟩ := b
      exact ⟨i, (cir_ne _).mpr (by rw [h2]; exact mul_ne_zero two_ne_zero hi)⟩
  · rintro ⟨_, a, i, hi⟩
    change (cir (2 * Real.pi * y 0)).1 + (cir (2 * Real.pi * y 1)).1 + (cir (2 * Real.pi * y 2)).1 + (cir (2 * Real.pi * y 3)).1 = 0 at a
    refine ⟨by rw [a]; norm_num, fun h => (cir_ne _).mp hi ?_⟩
    rw [h2, h i, mul_zero]

/-- the middle level is the model space -/
def hY : Y.XX ≃ₜ middleLevel ff where
  toFun x := ⟨hT.symm ⟨x.1, x.2.1⟩, (lev_iff _).mpr (by rw [hT.apply_symm_apply]; exact x.2)⟩
  invFun p := ⟨hT p.1, (lev_iff _).mp p.2⟩
  left_inv x := by apply Subtype.ext; change ((hT (hT.symm _) : Ts.XT) : Ts.E8) = _; rw [hT.apply_symm_apply]
  right_inv p := by apply Subtype.ext; change hT.symm (hT p.1) = _; rw [hT.symm_apply_apply]
  continuous_toFun := Continuous.subtype_mk (hT.symm.continuous.comp (continuous_subtype_val.subtype_mk _)) _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp (hT.continuous.comp continuous_subtype_val)) _

theorem main : OMA.R_mo_69819_R1.H1 := by
  refine ⟨cT, mT, ?_, ff, ff_morse, ?_⟩
  · obtain ⟨z, hz⟩ := Ts.fund
    exact ⟨tr hT.symm z, tr_fund hT.symm hz⟩
  · obtain ⟨z, c, h1, h2, h3, h4⟩ := Y.fin_norm
    exact ⟨tr hY z, tr hY c, tr_fund hY h1, tr_lf hY h2, tr_bdry hY h3, tr_sum hY h4⟩

end Mo
end
end Tor
end

/-- The four-torus has a self-indexing Morse function whose regular middle level has a fundamental class of finite norm. -/
theorem OMA.solution : OMA.R_mo_69819_R1.H1 := Tor.Mo.main
