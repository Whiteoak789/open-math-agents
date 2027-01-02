import OMAReductions.R_mo_496403_R1
import Mathlib

/-!
# The local orientation criterion for a signed tetrahedral cover

Target: `mo-496403.R1.H3`, a step of the reduction `reductions/mo-496403.R1.lean`.
Question: https://mathoverflow.net/questions/496403

Let `X` be a closed 3-manifold, covered by finitely many singular tetrahedra whose interior points have no other
preimage. If a sum of these tetrahedra with coefficients `1` or `-1` is a cycle, then it is a fundamental class: it
generates the infinite cyclic group `H_3(X, X - x)` at every point `x`.

**The result is standard.** See A. Hatcher, *Algebraic Topology*, section 3.3, for fundamental classes and local
orientations, and section 2.1 for excision. No novelty is claimed. Only a topological manifold structure is used, and no
condition on the faces of the tetrahedra is needed beyond the hypotheses of the step.

Mathlib has no excision theorem for singular homology, so the file proves what it needs, with integer chains throughout.

1. Parts Tup, Sng, Sml: barycentric subdivision is defined on chains of vertex tuples by coning, then carried to singular
   chains. It is natural, chain homotopic to the identity, and its iterates are small for any open cover.
2. Part Cmb: a labelling of points by the four vertices, as in Sperner's lemma, gives an integer degree. It is the
   determinant of the label matrix. It vanishes on boundaries and detects the class of a relative cycle.
3. Parts Str, Mod: chains in the standard simplex are straightened. At an interior point the identity simplex generates
   the local homology, and no nonzero multiple of it is trivial.
4. Part Loc: a simplex with a continuous section near a point generates the local homology there.
5. Part Fin: interiors of the closed cells `t i` are dense (Baire), so near every point there is a good point of some
   `t i`. There the cycle is a unit multiple of the generator, and the local degree is locally constant.
   Invariance of domain is not used.
-/

/-! ### Part: Tup -/
section
namespace Fnd
open Finset
noncomputable section

abbrev T (α : Type) (n : ℕ) := (Fin n → α) →₀ ℤ
variable {α β γ : Type}

def d (n : ℕ) : T α (n+1) →ₗ[ℤ] T α n :=
  Finsupp.linearCombination ℤ fun v => ∑ i : Fin (n+1), Finsupp.single (v ∘ i.succAbove) ((-1 : ℤ)^i.val)

def cone {n : ℕ} (a : α) : T α n →ₗ[ℤ] T α (n+1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v => (Fin.cons a v : Fin (n+1) → α))

def mp {n : ℕ} (f : α → β) : T α n →ₗ[ℤ] T β n := Finsupp.lmapDomain ℤ ℤ (fun v => f ∘ v)

def e (v : Fin n → α) : T α n := Finsupp.single v 1

lemma d_e (v : Fin (n+1) → α) : d n (e v) = ∑ i : Fin (n+1), ((-1 : ℤ)^i.val) • e (v ∘ i.succAbove) := by
  simp [d, e]

lemma cone_e (a : α) (v : Fin n → α) : cone a (e v) = e (Fin.cons a v : Fin (n+1) → α) := by
  simp [cone, e, Finsupp.lmapDomain_apply]

lemma mp_e (f : α → β) (v : Fin n → α) : mp f (e v) = e (f ∘ v) := by
  simp [mp, e, Finsupp.lmapDomain_apply]

lemma ext_e {M : Type*} [AddCommGroup M] {f g : T α n →ₗ[ℤ] M} (h : ∀ v, f (e v) = g (e v)) : f = g := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  exact h v

/-- define a linear map on tuples -/
def lft {M : Type*} [AddCommGroup M] (f : (Fin n → α) → M) : T α n →ₗ[ℤ] M := Finsupp.linearCombination ℤ f

@[simp] lemma lft_e {M : Type*} [AddCommGroup M] (f : (Fin n → α) → M) (v : Fin n → α) : lft f (e v) = f v := by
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
  have : (d 0).comp (cone a) = (LinearMap.id : T α 0 →ₗ[ℤ] T α 0) := by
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
    have : (d 0).comp (d 1) = (0 : T α 2 →ₗ[ℤ] T α 0) := by
      apply ext_e
      intro v
      rw [LinearMap.comp_apply, cons_eta, d_cone, map_sub, d_cone0, sub_self, LinearMap.zero_apply]
    exact congrArg (fun f => f c) this
  | succ n ih =>
    intro c
    have : (d (n+1)).comp (d (n+2)) = (0 : T α (n+3) →ₗ[ℤ] T α (n+1)) := by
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
def sd (b : ∀ n, (Fin (n+1) → α) → α) : ∀ n, T α n →ₗ[ℤ] T α n
  | 0 => LinearMap.id
  | n+1 => lft fun v => cone (b n v) (sd b n (d n (e v)))

def th (b : ∀ n, (Fin (n+1) → α) → α) : ∀ n, T α n →ₗ[ℤ] T α (n+1)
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
def pr (f g : α → β) : ∀ n, T α n →ₗ[ℤ] T β (n+1)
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
def All (S : Set α) (n : ℕ) : Submodule ℤ (T α n) := Finsupp.supported ℤ ℤ {v | ∀ i, v i ∈ S}

lemma e_mem {S : Set α} {v : Fin n → α} (h : ∀ i, v i ∈ S) : e v ∈ All S n := Finsupp.single_mem_supported ℤ _ h

lemma All_le {S : Set α} {M : Type*} [AddCommGroup M] (N : Submodule ℤ M) (f : T α n →ₗ[ℤ] M)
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
end Fnd
end

/-! ### Part: Cmb -/
section
namespace Fnd
open Finset
noncomputable section
variable {α : Type}

/-- signed count of complete labelings -/
def D : T (Fin 4) 4 →ₗ[ℤ] ℤ := lft fun v => Matrix.det (Matrix.of fun i j : Fin 4 => if v i = j then (1 : ℤ) else 0)

lemma D_d (c : T (Fin 4) 5) : D (d 4 c) = 0 := by
  have : D.comp (d 4) = 0 := by
    apply ext_e
    intro u
    let M : Matrix (Fin 5) (Fin 5) ℤ :=
      Matrix.of fun i j => (Fin.cons 1 (fun j : Fin 4 => if u i = j then (1 : ℤ) else 0) : Fin 5 → ℤ) j
    have h0 : M.det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨(Fin.cons 1 (fun _ => -1) : Fin 5 → ℤ), fun h => by simpa using congrFun h 0, ?_⟩
      funext i
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_succ (n := 4)]
    rw [Matrix.det_succ_column_zero] at h0
    rw [LinearMap.comp_apply, d_e, map_sum, LinearMap.zero_apply, ← h0]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, D, lft_e, smul_eq_mul]
    simp only [M, Matrix.of_apply, Fin.cons_zero, mul_one]
    congr 1
  exact congrArg (fun f => f c) this

lemma D_miss (i : Fin 4) {c : T (Fin 4) 4} (hc : c ∈ All ({i}ᶜ : Set (Fin 4)) 4) : D c = 0 := by
  have := All_le (⊥ : Submodule ℤ ℤ) D (fun v hv => ?_) hc
  · simpa using this
  · rw [D, lft_e, Submodule.mem_bot]
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro j
    simpa using hv j

lemma D_id : D (e id) = 1 := by
  rw [D, lft_e, ← Matrix.det_one (n := Fin 4)]
  congr 1

/-- tuples with all entries in one member of a family -/
def F (O : Fin 4 → Set α) (n : ℕ) : Submodule ℤ (T α n) := ⨆ i, All (O i) n

lemma F_mem {O : Fin 4 → Set α} (i : Fin 4) {c : T α n} (h : c ∈ All (O i) n) : c ∈ F O n :=
  Submodule.mem_iSup_of_mem i h

lemma F_map {β : Type} {O : Fin 4 → Set α} {O' : Fin 4 → Set β} (f : T α n →ₗ[ℤ] T β m)
    (h : ∀ i, ∀ c ∈ All (O i) n, f c ∈ All (O' i) m) {c : T α n} (hc : c ∈ F O n) : f c ∈ F O' m := by
  have : F O n ≤ (F O' m).comap f := iSup_le fun i c hc => F_mem i (h i c hc)
  exact this hc

def Mis : Fin 4 → Set (Fin 4) := fun i => {i}ᶜ

/-- boundaries plus tuples with a missing label -/
def Tr : Submodule ℤ (T (Fin 4) 4) := LinearMap.range (d 4) ⊔ F Mis 4

lemma miss_of_eq {v : Fin 4 → Fin 4} (i j : Fin 4) (hij : i ≠ j) (h : v i = v j) : e v ∈ Tr := by
  have hs : ¬ Function.Surjective v := fun hs => hij ((Finite.injective_iff_surjective.mpr hs) h)
  unfold Function.Surjective at hs
  push Not at hs
  obtain ⟨k, hk⟩ := hs
  exact Submodule.mem_sup_right (F_mem k (e_mem fun l => hk l))

lemma swap_rel (v : Fin 4 → Fin 4) (k : Fin 3) : e (v ∘ Equiv.swap k.castSucc k.succ) + e v ∈ Tr := by
  have key : ∀ (u : Fin 5 → Fin 4), d 4 (e u) ∈ Tr := fun u => Submodule.mem_sup_left ⟨_, rfl⟩
  have ex : ∀ u : Fin 5 → Fin 4, d 4 (e u) = e (u ∘ Fin.succAbove 0) - e (u ∘ Fin.succAbove 1)
      + e (u ∘ Fin.succAbove 2) - e (u ∘ Fin.succAbove 3) + e (u ∘ Fin.succAbove 4) := by
    intro u
    rw [d_e, Fin.sum_univ_five]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, Fin.val_two, even_two, Even.neg_pow,
      one_pow, show ((3 : Fin 5).val) = 3 from rfl, show ((4 : Fin 5).val) = 4 from rfl]
    norm_num
    abel
  fin_cases k
  · let u : Fin 5 → Fin 4 := ![v 0, v 1, v 0, v 2, v 3]
    have h := key u
    rw [ex] at h
    have h0 : u ∘ Fin.succAbove 0 = v ∘ Equiv.swap (Fin.castSucc 0) (Fin.succ 0) := by
      funext j; fin_cases j <;> rfl
    have h2 : u ∘ Fin.succAbove 2 = v := by funext j; fin_cases j <;> rfl
    have h1 : e (u ∘ Fin.succAbove 1) ∈ Tr := miss_of_eq 0 1 (by decide) rfl
    have h3 : e (u ∘ Fin.succAbove 3) ∈ Tr := miss_of_eq 0 2 (by decide) rfl
    have h4 : e (u ∘ Fin.succAbove 4) ∈ Tr := miss_of_eq 0 2 (by decide) rfl
    rw [h0, h2] at h
    have := Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h h1) h3) h4
    convert this using 1
    abel_nf
    exact add_comm _ _
  · let u : Fin 5 → Fin 4 := ![v 0, v 1, v 2, v 1, v 3]
    have h := key u
    rw [ex] at h
    have h0 : u ∘ Fin.succAbove 1 = v ∘ Equiv.swap (Fin.castSucc 1) (Fin.succ 1) := by
      funext j; fin_cases j <;> rfl
    have h2 : u ∘ Fin.succAbove 3 = v := by funext j; fin_cases j <;> rfl
    have h1 : e (u ∘ Fin.succAbove 0) ∈ Tr := miss_of_eq 0 2 (by decide) rfl
    have h3 : e (u ∘ Fin.succAbove 2) ∈ Tr := miss_of_eq 1 2 (by decide) rfl
    have h4 : e (u ∘ Fin.succAbove 4) ∈ Tr := miss_of_eq 1 3 (by decide) rfl
    rw [h0, h2] at h
    have := Submodule.neg_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h h1) h3) h4)
    convert this using 1
    abel_nf
    exact add_comm _ _
  · let u : Fin 5 → Fin 4 := ![v 0, v 1, v 2, v 3, v 2]
    have h := key u
    rw [ex] at h
    have h0 : u ∘ Fin.succAbove 2 = v ∘ Equiv.swap (Fin.castSucc 2) (Fin.succ 2) := by
      funext j; fin_cases j <;> rfl
    have h2 : u ∘ Fin.succAbove 4 = v := by funext j; fin_cases j <;> rfl
    have h1 : e (u ∘ Fin.succAbove 0) ∈ Tr := miss_of_eq 1 3 (by decide) rfl
    have h3 : e (u ∘ Fin.succAbove 1) ∈ Tr := miss_of_eq 1 3 (by decide) rfl
    have h4 : e (u ∘ Fin.succAbove 3) ∈ Tr := miss_of_eq 2 3 (by decide) rfl
    rw [h0, h2] at h
    have := Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ h h1) h3) h4
    convert this using 1
    abel_nf
    exact add_comm _ _

lemma perm_rel (g : Equiv.Perm (Fin 4)) : ∃ a : ℤ, e (g : Fin 4 → Fin 4) - a • e id ∈ Tr := by
  have hg : g ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
  induction hg using Submonoid.closure_induction_right with
  | one => exact ⟨1, by simp⟩
  | mul_right x _ y hy ih =>
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨a, ha⟩ := ih
    refine ⟨-a, ?_⟩
    have := Submodule.sub_mem _ (swap_rel x k) ha
    convert this using 1
    rw [neg_smul, Equiv.Perm.coe_mul]
    abel

lemma lab_rel (c : T (Fin 4) 4) : ∃ a : ℤ, c - a • e id ∈ Tr := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨a + b, ?_⟩
    convert Submodule.add_mem _ ha hb using 1
    rw [add_smul]; abel
  | single v m =>
    have hv : ∃ a : ℤ, e v - a • e id ∈ Tr := by
      by_cases hi : Function.Injective v
      · exact perm_rel (Equiv.ofBijective v (Finite.injective_iff_bijective.mp hi))
      · simp only [Function.Injective, not_forall] at hi
        obtain ⟨i, j, h, hij⟩ := hi
        exact ⟨0, by simpa using miss_of_eq i j hij h⟩
    obtain ⟨a, ha⟩ := hv
    refine ⟨m * a, ?_⟩
    convert Submodule.smul_mem _ m ha using 1
    rw [smul_sub, smul_smul, show (Finsupp.single v m : T (Fin 4) 4) = m • e v by rw [e, Finsupp.smul_single, smul_eq_mul, mul_one]]

/-- labels adapted to a family of sets -/
structure Lab (O : Fin 4 → Set α) where
  L : α → Fin 4
  p : Fin 4 → α
  hL : ∀ i, ∀ x ∈ O i, L x ≠ i
  hp : ∀ i j, j ≠ i → p j ∈ O i
  hLp : ∀ j, L (p j) = j

variable {O : Fin 4 → Set α} (A : Lab O)

lemma Lab.gen {w : T α 4} (hw : d 3 w ∈ F O 3) :
    ∃ a : ℤ, w - a • e A.p ∈ LinearMap.range (d 4) ⊔ F O 4 := by
  obtain ⟨a, ha⟩ := lab_rel (mp A.L w)
  refine ⟨a, ?_⟩
  have h1 : mp A.p (mp A.L w - a • e id) ∈ LinearMap.range (d 4) ⊔ F O 4 := by
    obtain ⟨_, ⟨b, rfl⟩, f, hf, h⟩ := Submodule.mem_sup.mp ha
    rw [← h, map_add, mp_d]
    refine Submodule.add_mem_sup ⟨_, rfl⟩ (F_map (O := Mis) _ (fun i c hc => ?_) hf)
    exact mp_All (fun j hj => A.hp i j hj) hc
  rw [map_sub, map_smul, mp_e, mp_mp, Function.comp_id] at h1
  have h2 := d_pr (id : α → α) (A.p ∘ A.L) 3 w
  have h3 : pr (id : α → α) (A.p ∘ A.L) 3 (d 3 w) ∈ F O 4 := by
    refine F_map _ (fun i c hc => ?_) hw
    exact pr_All (fun x hx => hx) (fun x hx => A.hp i _ (A.hL i x hx)) 3 hc
  have h4 : mp (id : α → α) w = w := by
    have : mp (id : α → α) = (LinearMap.id : T α 4 →ₗ[ℤ] T α 4) := ext_e fun v => by rw [mp_e]; rfl
    rw [this]; rfl
  rw [h4] at h2
  have h5 : w - a • e A.p = (mp (A.p ∘ A.L) w - a • e A.p) - (d 4 (pr id (A.p ∘ A.L) 4 w) + pr id (A.p ∘ A.L) 3 (d 3 w)) := by
    rw [h2]; abel
  rw [h5]
  exact Submodule.sub_mem _ h1 (Submodule.add_mem_sup ⟨_, rfl⟩ h3)

def Lab.deg : T α 4 →ₗ[ℤ] ℤ := D.comp (mp A.L)

lemma Lab.deg_d (c : T α 5) : A.deg (d 4 c) = 0 := by
  rw [Lab.deg, LinearMap.comp_apply, mp_d, D_d]

lemma Lab.deg_F {c : T α 4} (hc : c ∈ F O 4) : A.deg c = 0 := by
  have : F O 4 ≤ LinearMap.ker A.deg := iSup_le fun i c hc =>
    D_miss i (mp_All (S' := ({i}ᶜ : Set (Fin 4))) (fun x hx => A.hL i x hx) hc)
  exact this hc

lemma Lab.deg_p : A.deg (e A.p) = 1 := by
  rw [Lab.deg, LinearMap.comp_apply, mp_e, show A.L ∘ A.p = id from funext A.hLp, D_id]

end
end Fnd
end

/-! ### Part: Sng -/
section
namespace Fnd
open Finset OMA.S_mo_496403
noncomputable section

abbrev Dl (n : ℕ) := ↥(stdSimplex ℝ (Fin (n+1)))
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def sg (σ : Simplex X n) : Chains ℤ X n := Finsupp.single σ 1

def lf {M : Type*} [AddCommGroup M] (f : Simplex X n → M) : Chains ℤ X n →ₗ[ℤ] M := Finsupp.linearCombination ℤ f

@[simp] lemma lf_sg {M : Type*} [AddCommGroup M] (f : Simplex X n → M) (σ : Simplex X n) : lf f (sg σ) = f σ := by
  simp [lf, sg]

lemma ext_sg {M : Type*} [AddCommGroup M] {f g : Chains ℤ X n →ₗ[ℤ] M} (h : ∀ σ, f (sg σ) = g (sg σ)) : f = g := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  exact h v

def push (f : C(X,Y)) : Chains ℤ X n →ₗ[ℤ] Chains ℤ Y n := Finsupp.lmapDomain ℤ ℤ (fun σ => f.comp σ)

lemma push_sg (f : C(X,Y)) (σ : Simplex X n) : push f (sg σ) = sg (f.comp σ) := by
  simp [push, sg, Finsupp.lmapDomain_apply]

abbrev bd (X : Type) [TopologicalSpace X] (n : ℕ) : Chains ℤ X (n+1) →ₗ[ℤ] Chains ℤ X n := boundary

lemma bd_sg (σ : Simplex X (n+1)) : bd X n (sg σ) = ∑ i : Fin (n+2), ((-1 : ℤ)^i.val) • sg (face σ i) := by
  simp [boundary, sg]

lemma push_bd (f : C(X,Y)) (c : Chains ℤ X (n+1)) : push f (bd X n c) = bd Y n (push f c) := by
  have : (push f).comp (bd X n) = (bd Y n).comp (push f) := by
    apply ext_sg
    intro σ
    simp only [LinearMap.comp_apply, bd_sg, map_sum, map_smul, push_sg]
    rfl
  exact congrArg (fun f => f c) this

lemma push_push (f : C(X,Y)) (g : C(Y,Z)) (c : Chains ℤ X n) : push g (push f c) = push (g.comp f) c := by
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
def re : T K (n+1) →ₗ[ℤ] Chains ℤ K n := Finsupp.lmapDomain ℤ ℤ (fun v => R hK v)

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

def Sd (X : Type) [TopologicalSpace X] (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Chains ℤ X n :=
  lf fun σ => push σ (re (Dn n) (sd (bary (Dn n)) (n+1) (e (Vt n))))

def Th (X : Type) [TopologicalSpace X] (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Chains ℤ X (n+1) :=
  lf fun σ => push σ (re (Dn n) (th (bary (Dn n)) (n+1) (e (Vt n))))

lemma Sd_push (f : C(X,Y)) (c : Chains ℤ X n) : push f (Sd X n c) = Sd Y n (push f c) := by
  have : (push f).comp (Sd X n) = (Sd Y n).comp (push f) := by
    apply ext_sg
    intro σ
    simp only [LinearMap.comp_apply, push_sg, Sd, lf_sg, push_push]
  exact congrArg (fun f => f c) this

lemma Th_push (f : C(X,Y)) (c : Chains ℤ X n) : push f (Th X n c) = Th Y n (push f c) := by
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

lemma bd_Sd (c : Chains ℤ X (n+1)) : bd X n (Sd X (n+1) c) = Sd X n (bd X n c) := by
  have : (bd X n).comp (Sd X (n+1)) = (Sd X n).comp (bd X n) := by
    apply ext_sg
    intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, sg_eq, ← push_bd, ← Sd_push, ← Sd_push, ← push_bd, Sd_re, ← re_d, ← re_d,
      d_sd, Sd_re]
  exact congrArg (fun f => f c) this

lemma bd_Th (c : Chains ℤ X (n+1)) :
    bd X (n+1) (Th X (n+1) c) + Th X n (bd X n c) = c - Sd X (n+1) c := by
  have : (bd X (n+1)).comp (Th X (n+1)) + (Th X n).comp (bd X n) = LinearMap.id - Sd X (n+1) := by
    apply ext_sg
    intro σ
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply, sg_eq,
      ← push_bd, ← Sd_push, ← Th_push, ← Th_push, ← push_bd, Sd_re, Th_re, ← re_d, ← re_d, Th_re, ← map_add, ← map_add, d_th,
      map_sub, map_sub]
  exact congrArg (fun f => f c) this

lemma bd_bd (c : Chains ℤ X (n+2)) : bd X n (bd X (n+1) c) = 0 := by
  have : (bd X n).comp (bd X (n+1)) = 0 := by
    apply ext_sg
    intro σ
    rw [LinearMap.comp_apply, sg_eq, ← push_bd, ← push_bd, ← re_d, ← re_d, d_d, map_zero, map_zero, LinearMap.zero_apply]
  exact congrArg (fun f => f c) this

/-- chains of simplices inside a set -/
def In (S : Set X) (n : ℕ) : Submodule ℤ (Chains ℤ X n) := Finsupp.supported ℤ ℤ {σ | ∀ x, σ x ∈ S}

lemma sg_mem {S : Set X} {σ : Simplex X n} (h : ∀ x, σ x ∈ S) : sg σ ∈ In S n := Finsupp.single_mem_supported ℤ _ h

lemma In_le {S : Set X} {M : Type*} [AddCommGroup M] (N : Submodule ℤ M) (f : Chains ℤ X n →ₗ[ℤ] M)
    (h : ∀ σ : Simplex X n, (∀ x, σ x ∈ S) → f (sg σ) ∈ N) {c : Chains ℤ X n} (hc : c ∈ In S n) : f c ∈ N := by
  have : In S n ≤ N.comap f := by
    unfold In
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    exact h v hv
  exact this hc

lemma In_mono {S S' : Set X} (h : S ⊆ S') {c : Chains ℤ X n} (hc : c ∈ In S n) : c ∈ In S' n :=
  fun σ hσ x => h (show σ x ∈ S from hc hσ x)

lemma push_In {S : Set X} {S' : Set Y} (f : C(X,Y)) (h : ∀ x ∈ S, f x ∈ S') {c : Chains ℤ X n} (hc : c ∈ In S n) :
    push f c ∈ In S' n := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [push_sg]
  exact sg_mem fun x => h _ (hσ x)

lemma top_In (c : Chains ℤ X n) : c ∈ In (Set.univ : Set X) n := fun _ _ _ => trivial

lemma bd_In {S : Set X} {c : Chains ℤ X (n+1)} (hc : c ∈ In S (n+1)) : bd X n c ∈ In S n := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [bd_sg]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (sg_mem fun x => hσ _)

lemma Sd_In {S : Set X} {c : Chains ℤ X n} (hc : c ∈ In S n) : Sd X n c ∈ In S n := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [Sd, lf_sg]
  exact push_In (S := Set.univ) σ (fun x _ => hσ x) (top_In _)

lemma Th_In {S : Set X} {c : Chains ℤ X n} (hc : c ∈ In S n) : Th X n c ∈ In S (n+1) := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [Th, lf_sg]
  exact push_In (S := Set.univ) σ (fun x _ => hσ x) (top_In _)

lemma avoids_iff {x : X} {c : Chains ℤ X n} : Avoids x c ↔ c ∈ In ({x}ᶜ : Set X) n := by
  unfold Avoids In
  rw [Finsupp.mem_supported]
  constructor
  · intro h σ hσ y hy
    exact h σ hσ ⟨y, hy⟩
  · rintro h σ hσ ⟨y, hy⟩
    exact h hσ y hy

lemma re_In {S : Set E} (hS : Convex ℝ S) {c : T K (n+1)} (hc : c ∈ All ((↑) ⁻¹' S : Set K) (n+1)) :
    re hK c ∈ In ((↑) ⁻¹' S : Set K) n := by
  refine All_le _ _ (fun v hv => ?_) hc
  rw [re_e]
  exact sg_mem fun x => hS.sum_mem (fun i _ => x.2.1 i) x.2.2 (fun i _ => hv i)

end
end Fnd
end

/-! ### Part: Sml -/
section
namespace Fnd
open Finset OMA.S_mo_496403 Filter
noncomputable section
variable {X : Type} [TopologicalSpace X]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK : Convex ℝ K)

/-- tuples in `S` with pairwise distances at most `r` -/
def Sm (S : Set E) (r : ℝ) (n : ℕ) : Submodule ℤ (T K n) :=
  Finsupp.supported ℤ ℤ {v | (∀ i, (v i : E) ∈ S) ∧ ∀ i j, dist (v i : E) (v j) ≤ r}

lemma Sm_e {S : Set E} {r : ℝ} {v : Fin n → K} (h : ∀ i, (v i : E) ∈ S) (h' : ∀ i j, dist (v i : E) (v j) ≤ r) :
    e v ∈ Sm S r n := Finsupp.single_mem_supported ℤ _ ⟨h, h'⟩

lemma Sm_le {S : Set E} {r : ℝ} {M : Type*} [AddCommGroup M] (N : Submodule ℤ M) (f : T K n →ₗ[ℤ] M)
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
    {c : Chains ℤ X n} (hc : c ∈ In S n) : ∀ᶠ m in atTop, ((Sd X n)^m) c ∈ ⨆ i, In (U i) n := by
  let N : Submodule ℤ (Chains ℤ X n) :=
    { carrier := {c | ∀ᶠ m in atTop, ((Sd X n)^m) c ∈ ⨆ i, In (U i) n}
      add_mem' := fun {a b} ha hb => by
        filter_upwards [ha, hb] with m h1 h2
        rw [map_add]; exact Submodule.add_mem _ h1 h2
      zero_mem' := Eventually.of_forall fun m => by rw [map_zero]; exact Submodule.zero_mem _
      smul_mem' := fun a b hb => by
        filter_upwards [hb] with m h1
        rw [map_smul]; exact Submodule.smul_mem _ _ h1 }
  exact In_le N LinearMap.id (fun σ hσ => small_sg σ U hU fun x => h _ (hσ x)) hc

/-- boundaries plus chains avoiding a point -/
def Bd (x : X) (n : ℕ) : Submodule ℤ (Chains ℤ X n) := LinearMap.range (bd X n) ⊔ In ({x}ᶜ) n

lemma bd_Sd_pow (m : ℕ) (c : Chains ℤ X (n+1)) : bd X n (((Sd X (n+1))^m) c) = ((Sd X n)^m) (bd X n c) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, bd_Sd, ih, pow_succ', Module.End.mul_apply]

lemma Sd_pow_In {S : Set X} {c : Chains ℤ X n} (hc : c ∈ In S n) (m : ℕ) : ((Sd X n)^m) c ∈ In S n := by
  induction m with
  | zero => exact hc
  | succ m ih => rw [pow_succ', Module.End.mul_apply]; exact Sd_In ih

/-- subdividing a relative cycle does not change its class -/
lemma Sd_rel' {ι : Type} {S : ι → Set X} (m : ℕ) {c : Chains ℤ X (n+1)} (hc : bd X n c ∈ ⨆ i, In (S i) n) :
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

lemma Sd_rel {x : X} (m : ℕ) {c : Chains ℤ X (n+1)} (hc : bd X n c ∈ In ({x}ᶜ) n) :
    c - ((Sd X (n+1))^m) c ∈ Bd x (n+1) := by
  obtain ⟨b, f, hf, h⟩ := Sd_rel' (ι := Unit) (S := fun _ => {x}ᶜ) m (c := c) (by simpa using hc)
  rw [h]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (by simpa using hf)

end
end Fnd
end

/-! ### Part: Str -/
section
namespace Fnd
open Finset OMA.S_mo_496403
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

/-- straight line homotopy from a simplex to the affine simplex on its vertices -/
def hm (σ : C(Dl n, K)) : C(K2 n, K) :=
  ⟨fun p => ⟨(1 - p.val.2) • (σ ⟨p.val.1, p.2.1⟩ : E) + p.val.2 • (R hK (σ ∘ Vt n) ⟨p.val.1, p.2.1⟩ : E),
    hK (σ _).2 (R hK _ _).2 (sub_nonneg.mpr p.2.2.2) p.2.2.1 (by ring)⟩, by
    have h1 : Continuous fun p : K2 n => (⟨p.val.1, p.2.1⟩ : Dl n) :=
      Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    have h2 : Continuous fun p : K2 n => p.val.2 := continuous_snd.comp continuous_subtype_val
    apply Continuous.subtype_mk
    exact ((continuous_const.sub h2).smul (continuous_subtype_val.comp (σ.continuous.comp h1))).add
      (h2.smul (continuous_subtype_val.comp ((R hK _).continuous.comp h1)))⟩

/-- vertices of a singular chain -/
def V : Chains ℤ K n →ₗ[ℤ] T K (n+1) := lf fun σ => e (σ ∘ Vt n)

lemma Vt_face (i : Fin (n+2)) (j : Fin (n+1)) : stdSimplex.map i.succAbove (Vt n j) = Vt (n+1) (i.succAbove j) :=
  stdSimplex.map_vertex _ _

lemma V_bd (c : Chains ℤ K (n+1)) : V (bd K n c) = d (n+1) (V c) := by
  have : V.comp (bd K n) = (d (n+1)).comp (V (K := K)) := by
    apply ext_sg
    intro σ
    rw [LinearMap.comp_apply, LinearMap.comp_apply, bd_sg, V, V, lf_sg, d_e, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, lf_sg]
    congr 2
    funext j
    exact congrArg σ (Vt_face i j)
  exact congrArg (fun f => f c) this

lemma V_re (c : T K (n+1)) : V (re hK c) = c := by
  have : V.comp (re hK) = (LinearMap.id : T K (n+1) →ₗ[ℤ] _) := by
    apply ext_e
    intro v
    rw [LinearMap.comp_apply, re_e, V, lf_sg, LinearMap.id_apply]
    congr 1
    funext j
    exact R_Vt hK v j
  exact congrArg (fun f => f c) this

lemma V_In {S : Set K} {c : Chains ℤ K n} (hc : c ∈ In S n) : V c ∈ All S (n+1) := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [V, lf_sg]
  exact e_mem fun i => hσ _

def Pm : Chains ℤ K n →ₗ[ℤ] Chains ℤ K (n+1) :=
  lf fun σ => push (hm hK σ) (re (cK2 n) (pr (i0 n) (i1 n) (n+1) (e (Vt n))))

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

lemma hm_fm (σ : C(Dl (n+1), K)) (i : Fin (n+2)) : (hm hK σ).comp (fm i) = hm hK (face σ i) := by
  ext p : 1
  apply Subtype.ext
  have h := congrArg (fun f : C(Dl n, K) => f ⟨p.val.1, p.2.1⟩) (face_R hK (σ ∘ Vt (n+1)) i)
  have h2 : (σ ∘ Vt (n+1)) ∘ i.succAbove = (face σ i) ∘ Vt n := by
    funext j
    exact (congrArg σ (Vt_face i j)).symm
  rw [h2] at h
  have h3 : (R hK (σ ∘ Vt (n+1))) (stdSimplex.map i.succAbove (⟨p.val.1, p.2.1⟩ : Dl n)) =
    R hK ((face σ i) ∘ Vt n) ⟨p.val.1, p.2.1⟩ := h
  change (1 - p.val.2) • (σ (stdSimplex.map i.succAbove (⟨p.val.1, p.2.1⟩ : Dl n)) : E) +
    p.val.2 • (R hK (σ ∘ Vt (n+1)) (stdSimplex.map i.succAbove (⟨p.val.1, p.2.1⟩ : Dl n)) : E) = _
  rw [h3]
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

lemma Pm_face (σ : Simplex K (n+1)) (i : Fin (n+2)) :
    push (hm hK σ) (re (cK2 (n+1)) (pr (i0 (n+1)) (i1 (n+1)) (n+1) (e (Vt (n+1) ∘ i.succAbove)))) = Pm hK (sg (face σ i)) := by
  rw [Pm, lf_sg, ← hm_fm, ← push_push, push_re _ _ _ (fm_af i),
    pr_mp (f := i0 n) (g := i1 n) (f' := i0 (n+1)) (g' := i1 (n+1)) (h := stdSimplex.map i.succAbove) (k := fm i)
      (hf := fun _ => rfl) (hg := fun _ => rfl), mp_e,
    show (stdSimplex.map i.succAbove) ∘ Vt n = Vt (n+1) ∘ i.succAbove from funext (Vt_face i)]

lemma bd_Pm (c : Chains ℤ K (n+1)) : bd K (n+1) (Pm hK c) + Pm hK (bd K n c) = re hK (V c) - c := by
  have : (bd K (n+1)).comp (Pm hK) + (Pm hK).comp (bd K n) = (re hK).comp V - LinearMap.id := by
    apply ext_sg
    intro σ
    have h1 : Pm hK (bd K n (sg σ)) =
        push (hm hK σ) (re (cK2 (n+1)) (pr (i0 (n+1)) (i1 (n+1)) (n+1) (d (n+1) (e (Vt (n+1)))))) := by
      rw [bd_sg, d_e]
      simp only [map_sum, map_smul, Pm_face]
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.id_apply, h1, Pm, lf_sg, ← push_bd, ← re_d, ← map_add, ← map_add, d_pr, map_sub, map_sub, mp_e, mp_e, re_e, re_e,
      push_sg, push_sg, V, lf_sg, re_e]
    congr 2
    · ext x : 1
      apply Subtype.ext
      change (hm hK σ (R (cK2 (n+1)) (i1 (n+1) ∘ Vt (n+1)) x) : E) = _
      rw [show R (cK2 (n+1)) (i1 (n+1) ∘ Vt (n+1)) x = i1 (n+1) x from R_lv _ _ x]
      change (1 - (1:ℝ)) • (σ x : E) + (1:ℝ) • (R hK (σ ∘ Vt (n+1)) x : E) = _
      rw [sub_self, zero_smul, one_smul, zero_add]
    · ext x : 1
      apply Subtype.ext
      change (hm hK σ (R (cK2 (n+1)) (i0 (n+1) ∘ Vt (n+1)) x) : E) = _
      rw [show R (cK2 (n+1)) (i0 (n+1) ∘ Vt (n+1)) x = i0 (n+1) x from R_lv _ _ x]
      change (1 - (0:ℝ)) • (σ x : E) + (0:ℝ) • (R hK (σ ∘ Vt (n+1)) x : E) = _
      rw [sub_zero, zero_smul, one_smul, add_zero]
  exact congrArg (fun f => f c) this

lemma Pm_In {S : Set E} (hS : Convex ℝ S) {c : Chains ℤ K n} (hc : c ∈ In ((↑) ⁻¹' S : Set K) n) :
    Pm hK c ∈ In ((↑) ⁻¹' S : Set K) (n+1) := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  rw [Pm, lf_sg]
  refine push_In (S := Set.univ) _ (fun p _ => ?_) (top_In _)
  refine hS (hσ _) ?_ (sub_nonneg.mpr p.2.2.2) p.2.2.1 (by ring)
  exact hS.sum_mem (fun i _ => (⟨p.val.1, p.2.1⟩ : Dl n).2.1 i) (⟨p.val.1, p.2.1⟩ : Dl n).2.2 (fun i _ => hσ _)

end
end Fnd
end

/-! ### Part: Mod -/
section
namespace Fnd
open Finset OMA.S_mo_496403 Filter
noncomputable section

abbrev D3 := Dl 3

/-- half spaces through an interior point -/
def H (u : D3) (i : Fin 4) : Set (Fin 4 → ℝ) := {v | v i < u.val i}
def O (u : D3) (i : Fin 4) : Set D3 := (↑) ⁻¹' H u i

lemma H_conv (u : D3) (i : Fin 4) : Convex ℝ (H u i) :=
  convex_halfSpace_lt (f := fun v : Fin 4 → ℝ => v i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _

lemma O_open (u : D3) (i : Fin 4) : IsOpen (O u i) :=
  isOpen_lt ((continuous_apply i).comp continuous_subtype_val) continuous_const

lemma O_cover {u x : D3} (h : x ≠ u) : ∃ i, x ∈ O u i := by
  by_contra! hn
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), u.val i ≤ x.val i := fun i _ => not_lt.mp (hn i)
  have h2 := (Finset.sum_eq_sum_iff_of_le h1).mp (u.2.2.trans x.2.2.symm)
  exact h (Subtype.ext (funext fun i => (h2 i (Finset.mem_univ i)).symm))

lemma O_ne {u x : D3} {i : Fin 4} (h : x ∈ O u i) : x ≠ u := by
  rintro rfl
  exact lt_irrefl (x.val i) h

lemma big (u x : D3) : ∃ j, u.val j ≤ x.val j := by
  by_contra! hn
  have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 4))) Finset.univ_nonempty (fun i _ => hn i)
  rw [u.2.2, x.2.2] at this
  exact lt_irrefl _ this

def lab (u : D3) (hu : ∀ j, 0 < u.val j) : Lab (O u) where
  L x := (big u x).choose
  p := Vt 3
  hL i x hx h := by
    have := (big u x).choose_spec
    rw [h] at this
    exact not_lt.mpr this hx
  hp i j hij := by
    change (Vt 3 j).val i < u.val i
    simpa [Vt, Pi.single_apply, hij.symm] using hu i
  hLp j := by
    have := (big u (Vt 3 j)).choose_spec
    by_contra h
    have h0 : (Vt 3 j).val (big u (Vt 3 j)).choose = 0 := by
      simp only [Vt, stdSimplex.vertex]
      exact Pi.single_eq_of_ne h _
    rw [h0] at this
    exact not_lt.mpr this (hu _)

lemma iS {X : Type} [TopologicalSpace X] {S : ι → Set X} {M : Type*} [AddCommGroup M] (N : Submodule ℤ M)
    (f : Chains ℤ X n →ₗ[ℤ] M) (h : ∀ i, ∀ c ∈ In (S i) n, f c ∈ N) {c : Chains ℤ X n} (hc : c ∈ ⨆ i, In (S i) n) : f c ∈ N :=
  (iSup_le fun i c hc => h i c hc : ⨆ i, In (S i) n ≤ N.comap f) hc

def idS : Simplex D3 3 := ContinuousMap.id _

variable {u : D3} (hu : ∀ j, 0 < u.val j)
include hu

lemma mod_gen {w : Chains ℤ D3 3} (hw : bd D3 2 w ∈ In ({u}ᶜ) 2) : ∃ a : ℤ, w - a • sg idS ∈ Bd u 3 := by
  obtain ⟨m, hm⟩ := (small (O u) (O_open u) (fun x hx => O_cover hx) hw).exists
  have h1 := Sd_rel m hw
  rw [← bd_Sd_pow] at hm
  set w1 := ((Sd D3 3)^m) w
  have h2 : d 3 (V w1) ∈ F (O u) 3 := by
    rw [← V_bd]
    exact iS _ V (fun i c hc => F_mem i (V_In hc)) hm
  obtain ⟨a, ha⟩ := (lab u hu).gen h2
  refine ⟨a, ?_⟩
  obtain ⟨_, ⟨b, rfl⟩, f, hf, h⟩ := Submodule.mem_sup.mp ha
  have h3 : re (Dn 3) (V w1) - a • sg idS ∈ Bd u 3 := by
    have h4 : re (Dn 3) (e (lab u hu).p) = sg idS := by
      change re (Dn 3) (e (Vt 3)) = _
      rw [re_e, R_id]; rfl
    rw [← h4, ← map_smul, ← map_sub, ← h, map_add, re_d]
    refine Submodule.add_mem_sup ⟨_, rfl⟩ ?_
    have : F (O u) 4 ≤ (In ({u}ᶜ : Set D3) 3).comap (re (Dn 3)) :=
      iSup_le fun i c hc => In_mono (fun x hx => O_ne hx) (re_In (Dn 3) (H_conv u i) hc)
    exact this hf
  have h5 : Pm (Dn 3) (bd D3 2 w1) ∈ In ({u}ᶜ : Set D3) 3 :=
    iS _ _ (fun i c hc => In_mono (fun x hx => O_ne hx) (Pm_In (Dn 3) (H_conv u i) hc)) hm
  have h6 := bd_Pm (Dn 3) w1
  have h7 : re (Dn 3) (V w1) - w1 ∈ Bd u 3 := by
    rw [← h6]; exact Submodule.add_mem_sup ⟨_, rfl⟩ h5
  have h8 : w - a • sg idS = (w - w1) - (re (Dn 3) (V w1) - w1) + (re (Dn 3) (V w1) - a • sg idS) := by abel
  rw [h8]
  exact Submodule.add_mem _ (Submodule.sub_mem _ h1 h7) h3

lemma bd_id : bd D3 2 (sg idS) ∈ ⨆ i, In (O u i) 2 := by
  rw [bd_sg]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i (sg_mem fun x => ?_))
  change (stdSimplex.map i.succAbove x).val i < u.val i
  have : (stdSimplex.map i.succAbove x).val i = 0 := by
    have h : (stdSimplex.map i.succAbove x).val i = ∑ k with i.succAbove k = i, x.val k := FunOnFinite.linearMap_apply_apply ..
    rw [h]
    apply Finset.sum_eq_zero
    intro k hk
    exact absurd (Finset.mem_filter.mp hk).2 (Fin.succAbove_ne i k)
  rw [this]; exact hu i

lemma bd_id' : bd D3 2 (sg idS) ∈ In ({u}ᶜ : Set D3) 2 :=
  iS _ LinearMap.id (fun _ _ hc => In_mono (fun _ hx => O_ne hx) hc) (bd_id hu)

lemma mod_free {a : ℤ} (h : a • sg idS ∈ Bd u 3) : a = 0 := by
  obtain ⟨_, ⟨b, rfl⟩, c, hc, h⟩ := Submodule.mem_sup.mp h
  obtain ⟨m, hm⟩ := (small (O u) (O_open u) (fun x hx => O_cover hx) hc).exists
  let A := lab u hu
  have hS : ∀ f ∈ ⨆ i, In (O u i) 3, A.deg (V f) = 0 := fun f hf => by
    have := iS (⊥ : Submodule ℤ ℤ) (A.deg.comp V) (fun i c hc => by
      rw [Submodule.mem_bot]; exact A.deg_F (F_mem i (V_In hc))) hf
    simpa using this
  have h1 : A.deg (V (((Sd D3 3)^m) (sg idS))) = 1 := by
    obtain ⟨b', f, hf, h'⟩ := Sd_rel' m (bd_id hu)
    have h2 := congrArg (fun c => A.deg (V c)) h'
    simp only [map_sub, map_add, V_bd, A.deg_d, hS f hf] at h2
    have h3 : A.deg (V (sg idS)) = 1 := by
      have := A.deg_p
      rw [V, lf_sg]
      exact this
    rw [h3] at h2
    linarith
  have h2 := congrArg (fun c => A.deg (V (((Sd D3 3)^m) c))) h
  simp only [map_add, map_smul, ← bd_Sd_pow, V_bd, A.deg_d, hS _ hm, h1] at h2
  simpa using h2.symm

end
end Fnd
end

/-! ### Part: Loc -/
section
namespace Fnd
open Finset OMA.S_mo_496403 Filter
noncomputable section
variable {X : Type} [TopologicalSpace X]

/-- a simplex with a continuous section over a set -/
structure Sec (φ : C(D3, X)) (N : Set X) where
  s : X → D3
  cont : ContinuousOn s N
  right : ∀ y ∈ N, φ (s y) = y
  left : ∀ v, φ v ∈ N → s (φ v) = v

/-- unique preimages over `N` give a continuous section -/
def sec [T2Space X] (φ : C(D3, X)) (N : Set X) (h : ∀ y ∈ N, ∃ v, φ v = y)
    (hi : ∀ v v', φ v ∈ N → φ v = φ v' → v = v') : Sec φ N := by
  classical
  let s : X → D3 := fun y => if hy : ∃ v, φ v = y then hy.choose else Vt 3 0
  have right : ∀ y ∈ N, φ (s y) = y := fun y hy => by
    simp only [s, dif_pos (h y hy)]; exact (h y hy).choose_spec
  have left : ∀ v, φ v ∈ N → s (φ v) = v := fun v hv => (hi _ _ hv (right _ hv).symm).symm
  refine ⟨s, ?_, right, left⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨φ '' C, (hC.isCompact.image φ.continuous).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hN⟩
    exact ⟨⟨s y, hy, right y hN⟩, hN⟩
  · rintro ⟨⟨v, hv, rfl⟩, hN⟩
    exact ⟨show s (φ v) ∈ C by rw [left v hN]; exact hv, hN⟩

variable {φ : C(D3, X)} {N : Set X} (A : Sec φ N)
open Classical in
def Sec.pb : Chains ℤ X n →ₗ[ℤ] Chains ℤ D3 n :=
  lf fun σ => if h : ∀ x, σ x ∈ N then sg ⟨fun x => A.s (σ x), A.cont.comp_continuous σ.continuous h⟩ else 0

lemma Sec.pb_sg {σ : Simplex X n} (h : ∀ x, σ x ∈ N) :
    A.pb (sg σ) = sg ⟨fun x => A.s (σ x), A.cont.comp_continuous σ.continuous h⟩ := by
  rw [Sec.pb, lf_sg, dif_pos h]

lemma ker_of {M : Type*} [AddCommGroup M] {S : Set X} (f g : Chains ℤ X n →ₗ[ℤ] M)
    (h : ∀ σ : Simplex X n, (∀ x, σ x ∈ S) → f (sg σ) = g (sg σ)) {c : Chains ℤ X n} (hc : c ∈ In S n) : f c = g c := by
  have := In_le (⊥ : Submodule ℤ M) (f - g) (fun σ hσ => by
    rw [Submodule.mem_bot, LinearMap.sub_apply, h σ hσ, sub_self]) hc
  rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at this

lemma Sec.pb_bd {c : Chains ℤ X (n+1)} (hc : c ∈ In N (n+1)) : A.pb (bd X n c) = bd D3 n (A.pb c) := by
  refine ker_of (A.pb.comp (bd X n)) ((bd D3 n).comp A.pb) (fun σ h => ?_) hc
  rw [LinearMap.comp_apply, LinearMap.comp_apply, A.pb_sg h, bd_sg, bd_sg, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, A.pb_sg (σ := face σ i) (fun x => h _)]
  rfl

lemma Sec.push_pb {c : Chains ℤ X n} (hc : c ∈ In N n) : push φ (A.pb c) = c := by
  refine ker_of ((push φ).comp A.pb) LinearMap.id (fun σ h => ?_) hc
  rw [LinearMap.comp_apply, A.pb_sg h, push_sg, LinearMap.id_apply]
  congr 1
  ext x
  exact A.right _ (h x)

lemma Sec.pb_push {c : Chains ℤ D3 n} (hc : c ∈ In (φ ⁻¹' N) n) : A.pb (push φ c) = c := by
  refine ker_of (A.pb.comp (push φ)) LinearMap.id (fun σ h => ?_) hc
  rw [LinearMap.comp_apply, push_sg, A.pb_sg (σ := φ.comp σ) (fun x => h x), LinearMap.id_apply]
  congr 1
  ext x : 1
  exact A.left _ (h x)

lemma Sec.pb_In {S : Set X} {c : Chains ℤ X n} (hc : c ∈ In S n) : A.pb c ∈ In (φ ⁻¹' S) n := by
  refine In_le _ _ (fun σ hσ => ?_) hc
  by_cases h : ∀ x, σ x ∈ N
  · rw [A.pb_sg h]
    refine sg_mem fun x => ?_
    change φ (A.s (σ x)) ∈ S
    rw [A.right _ (h x)]; exact hσ x
  · rw [Sec.pb, lf_sg, dif_neg h]; exact Submodule.zero_mem _

lemma split {x : X} {N0 : Set X} [T1Space X] (ho : IsOpen N0) (hx : x ∈ N0) (c : Chains ℤ X n) :
    ∃ m, ∃ a ∈ In N0 n, ∃ b ∈ In ({x}ᶜ : Set X) n, a + b = ((Sd X n)^m) c := by
  obtain ⟨m, hm⟩ := (small (fun b : Bool => cond b N0 {x}ᶜ) (fun b => by cases b <;> simp [ho])
    (fun y _ => by
      by_cases h : y = x
      · exact ⟨true, by simpa [h] using hx⟩
      · exact ⟨false, by simpa using h⟩) (top_In c)).exists
  rw [iSup_bool_eq] at hm
  exact ⟨m, Submodule.mem_sup.mp hm⟩

lemma sg_phi : push φ (sg idS) = sg φ := by rw [push_sg]; rfl

variable {u : D3} (hu : ∀ j, 0 < u.val j) {N0 : Set X} (ho : IsOpen N0) (hN : N0 ⊆ N) (hx : φ u ∈ N0) [T1Space X]
include hu ho hN hx A

/-- a simplex with a section near the point generates the local group -/
lemma Sec.gen {w : Chains ℤ X 3} (hw : bd X 2 w ∈ In ({φ u}ᶜ : Set X) 2) : ∃ a : ℤ, w - a • sg φ ∈ Bd (φ u) 3 := by
  obtain ⟨m, w1, h1, w2, h2, h⟩ := split ho hx w
  have h3 : bd X 2 w1 ∈ In ({φ u}ᶜ : Set X) 2 := by
    have : bd X 2 w1 = ((Sd X 2)^m) (bd X 2 w) - bd X 2 w2 := by rw [← bd_Sd_pow, ← h, map_add]; abel
    rw [this]
    exact Submodule.sub_mem _ (Sd_pow_In hw m) (bd_In h2)
  have h1' := In_mono hN h1
  have h4 : bd D3 2 (A.pb w1) ∈ In ({u}ᶜ : Set D3) 2 := by
    rw [← A.pb_bd h1']
    refine In_mono ?_ (A.pb_In h3)
    rintro v hv rfl
    exact hv rfl
  obtain ⟨a, ha⟩ := mod_gen hu h4
  refine ⟨a, ?_⟩
  obtain ⟨_, ⟨b, rfl⟩, f, hf, h5⟩ := Submodule.mem_sup.mp ha
  have h6 : w1 - a • sg φ = bd X 3 (push φ b) + push φ f := by
    rw [← push_bd, ← map_add, h5, map_sub, map_smul, A.push_pb h1', sg_phi]
  have h7 : push φ f ∈ In ({φ u}ᶜ : Set X) 3 := by
    refine push_In (S := ({u}ᶜ : Set D3)) (S' := ({φ u}ᶜ : Set X)) φ (fun v hv hv' => hv ?_) hf
    have hv'' : φ v = φ u := hv'
    have e1 := A.left v (by rw [hv'']; exact hN hx)
    rw [hv'', A.left u (hN hx)] at e1
    exact e1.symm
  have h8 : w - a • sg φ = (w - ((Sd X 3)^m) w) + (w1 - a • sg φ) + w2 := by rw [← h]; abel
  rw [h8, h6]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Sd_rel m hw) (Submodule.add_mem_sup ⟨_, rfl⟩ h7)) (Submodule.mem_sup_right h2)

/-- and it has infinite order if the section is defined on the whole image -/
lemma Sec.free (hr : ∀ v, φ v ∈ N) {a : ℤ} (h : a • sg φ ∈ Bd (φ u) 3) : a = 0 := by
  obtain ⟨_, ⟨b, rfl⟩, c, hc, h⟩ := Submodule.mem_sup.mp h
  obtain ⟨m, b1, h1, b2, h2, h3⟩ := split ho hx b
  have hp : ∀ {n} (c : Chains ℤ D3 n), push φ c ∈ In N n := fun c => push_In (S := Set.univ) φ (fun v _ => hr v) (top_In c)
  have e1 : ((Sd X 3)^m) (sg φ) = push φ (((Sd D3 3)^m) (sg idS)) := by
    rw [Sd_pow_sg, Sd_pow_sg, push_push]; rfl
  have e2 : a • ((Sd X 3)^m) (sg φ) - bd X 3 b1 = bd X 3 b2 + ((Sd X 3)^m) c := by
    rw [← map_smul, ← h, map_add, ← bd_Sd_pow, ← h3, map_add]; abel
  have e3 : bd X 3 b2 + ((Sd X 3)^m) c ∈ In ({φ u}ᶜ : Set X) 3 :=
    Submodule.add_mem _ (bd_In h2) (Sd_pow_In hc m)
  have e4 := A.pb_In e3
  rw [← e2, map_sub, map_smul, e1, A.pb_push (In_mono (fun v _ => hr v) (top_In _)), A.pb_bd (In_mono hN h1)] at e4
  have e5 : a • ((Sd D3 3)^m) (sg idS) ∈ Bd u 3 := by
    have : a • ((Sd D3 3)^m) (sg idS) = bd D3 3 (A.pb b1) + (a • ((Sd D3 3)^m) (sg idS) - bd D3 3 (A.pb b1)) := by abel
    rw [this]
    refine Submodule.add_mem_sup ⟨_, rfl⟩ (In_mono ?_ e4)
    rintro v hv rfl
    exact hv rfl
  apply mod_free hu
  have : a • sg idS = a • (sg idS - ((Sd D3 3)^m) (sg idS)) + a • ((Sd D3 3)^m) (sg idS) := by rw [smul_sub]; abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Sd_rel m (bd_id' hu))) e5

end
end Fnd
end

/-! ### Part: Fin -/
section
namespace Fnd
open Finset OMA.S_mo_496403 Filter
open scoped Topology
noncomputable section
variable {X : Type} [TopologicalSpace X]

def mid : D3 := stdSimplex.barycenter
lemma mid_val (j : Fin 4) : mid.val j = 1/4 := by simp [mid]
lemma mid_pos (j : Fin 4) : 0 < mid.val j := by rw [mid_val]; norm_num

/-- a small affine simplex in a chart -/
lemma chart_simplex [T2Space X] [ChartedSpace OMA.S_mo_496403.V X] (x : X) :
    ∃ φ : C(D3, X), Function.Injective φ ∧ φ mid = x ∧ x ∈ interior (Set.range φ) := by
  let c := chartAt OMA.S_mo_496403.V x
  have hx : x ∈ c.source := mem_chart_source OMA.S_mo_496403.V x
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp c.open_target (c x) (c.map_source hx)
  let q := r / 2
  have hq : 0 < q := half_pos hr
  let ψ : D3 → OMA.S_mo_496403.V := fun v j => c x j + q * (v.val j.succ - 1/4)
  have hψ : Continuous ψ := continuous_pi fun j =>
    continuous_const.add (continuous_const.mul (((continuous_apply _).comp continuous_subtype_val).sub continuous_const))
  have hle : ∀ (v : D3) j, v.val j ≤ 1 := fun v j => stdSimplex.le_one v j
  have hm : ∀ v, ψ v ∈ c.target := fun v => hb (by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    have h0 := v.2.1 j.succ
    have h1 := hle v j.succ
    rw [Real.dist_eq, show ψ v j - c x j = q * (v.val j.succ - 1/4) by simp [ψ], abs_mul, abs_of_pos hq]
    have : |v.val j.succ - 1/4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc q * _ ≤ q * 1 := mul_le_mul_of_nonneg_left this hq.le
      _ < r := by rw [mul_one]; exact half_lt_self hr)
  let φ : C(D3, X) := ⟨fun v => c.symm (ψ v), c.continuousOn_symm.comp_continuous hψ hm⟩
  have hmid : φ mid = x := by
    have : ψ mid = c x := by
      funext j
      simp only [ψ, mid_val]; ring
    change c.symm (ψ mid) = x
    rw [this, c.left_inv hx]
  refine ⟨φ, ?_, hmid, ?_⟩
  · intro v w h
    have h1 : ψ v = ψ w := c.symm.injOn (hm v) (hm w) h
    have h2 : ∀ j : Fin 3, v.val j.succ = w.val j.succ := fun j => by
      have := congrFun h1 j
      simp only [ψ] at this
      have h3 := mul_left_cancel₀ hq.ne' (add_left_cancel this)
      linarith
    apply Subtype.ext
    funext j
    refine Fin.cases ?_ h2 j
    have a := v.2.2
    have b := w.2.2
    rw [Fin.sum_univ_succ] at a b
    rw [Finset.sum_congr rfl fun j _ => h2 j] at a
    linarith
  · rw [mem_interior]
    refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) (q/12), ?_, c.isOpen_inter_preimage Metric.isOpen_ball, hx, ?_⟩
    · rintro y ⟨hy, hyb⟩
      have hyb' : ∀ j, |c y j - c x j| < q/12 := fun j => by
        rw [← Real.dist_eq]; exact (dist_pi_lt_iff (by positivity)).mp hyb j
      let g : Fin 3 → ℝ := fun j => (c y j - c x j) / q + 1/4
      have hg : ∀ j, 1/6 < g j ∧ g j < 1/3 := fun j => by
        obtain ⟨h1, h2⟩ := abs_lt.mp (hyb' j)
        have h3 : -(1/12) < (c y j - c x j) / q := by rw [lt_div_iff₀ hq]; linarith
        have h4 : (c y j - c x j) / q < 1/12 := by rw [div_lt_iff₀ hq]; linarith
        constructor <;> simp only [g] <;> linarith
      let v : D3 := ⟨(Fin.cons (1 - ∑ j, g j) g : Fin 4 → ℝ), fun j => by
        refine Fin.cases ?_ (fun j => ?_) j
        · rw [Fin.cons_zero, Fin.sum_univ_three]
          linarith [(hg 0).2, (hg 1).2, (hg 2).2]
        · rw [Fin.cons_succ]; linarith [(hg j).1], by
        rw [Fin.sum_univ_succ]; simp⟩
      refine ⟨v, ?_⟩
      have : ψ v = c y := by
        funext j
        change c x j + q * ((Fin.cons (1 - ∑ j, g j) g : Fin 4 → ℝ) j.succ - 1/4) = c y j
        rw [Fin.cons_succ]
        simp only [g]
        field_simp
        ring
      change c.symm (ψ v) = y
      rw [this, c.left_inv hy]
    · exact Metric.mem_ball_self (by positivity)

/-- a chain avoiding a point avoids a neighbourhood -/
lemma avoid_nhd [T2Space X] {x : X} {c : Chains ℤ X n} (hc : c ∈ In ({x}ᶜ : Set X) n) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, c ∈ In ({y}ᶜ : Set X) n := by
  refine ⟨⋂ σ ∈ c.support, (Set.range σ)ᶜ, ?_, ?_, ?_⟩
  · exact isOpen_biInter_finset fun σ _ => (isCompact_range σ.continuous).isClosed.isOpen_compl
  · simp only [Set.mem_iInter]
    rintro σ hσ ⟨v, hv⟩
    exact hc hσ v hv
  · intro y hy σ hσ v hv
    simp only [Set.mem_iInter] at hy
    exact hy σ hσ ⟨v, hv⟩

/-- interior points of the simplex are dense -/
lemma interior_dense {W : Set D3} (hW : IsOpen W) (hne : W.Nonempty) : ∃ v ∈ W, ∀ j, 0 < v.val j := by
  obtain ⟨v, hv⟩ := hne
  let f : unitInterval → D3 := fun t => ⟨(1 - t.val) • v.val + t.val • mid.val,
    (convex_stdSimplex ℝ _) v.2 mid.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩
  have hf : Continuous f := Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add (continuous_subtype_val.smul continuous_const)) _
  have h0 : f 0 = v := by
    apply Subtype.ext
    change (1 - (0:ℝ)) • v.val + (0:ℝ) • mid.val = v.val
    simp
  have ho : IsOpen (f ⁻¹' W) := hW.preimage hf
  have hm : (0 : unitInterval) ∈ f ⁻¹' W := by rw [Set.mem_preimage, h0]; exact hv
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp ho 0 hm
  let t : unitInterval := ⟨min (ε/2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ht0 : 0 < t.val := lt_min (by positivity) one_pos
  refine ⟨f t, hb ?_, fun j => ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |t.val - 0| < ε
    rw [sub_zero, abs_of_pos ht0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  · change 0 < (1 - t.val) * v.val j + t.val * mid.val j
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) (v.2.1 j)) (mul_pos ht0 (mid_pos j))

lemma bd_avoid {σ : C(D3, X)} {u : D3} (hu : ∀ j, 0 < u.val j) (h : ∀ v, σ v = σ u → v = u) :
    bd X 2 (sg σ) ∈ In ({σ u}ᶜ : Set X) 2 := by
  rw [← sg_phi, ← push_bd]
  exact push_In (S := ({u}ᶜ : Set D3)) (S' := ({σ u}ᶜ : Set X)) σ (fun v hv hv' => hv (h v hv')) (bd_id' hu)

theorem fundamental [T2Space X] [CompactSpace X] [ChartedSpace OMA.S_mo_496403.V X] (k : ℕ) (t : Fin k → Simplex X 3) (s : Fin k → ℤ)
    (cov : ∀ x : X, ∃ i u, t i u = x)
    (inj : ∀ i u l v', t i u = t l v' → (∀ j, 0 < u.val j) → i = l ∧ u = v')
    (one : ∀ i, |s i| = 1) (cyc : boundary (∑ i, Finsupp.single (t i) (s i)) = 0) :
    Fundamental (∑ i, Finsupp.single (t i) (s i)) := by
  set z : Chains ℤ X 3 := ∑ i, Finsupp.single (t i) (s i) with hz
  have hz' : z = ∑ i, s i • sg (t i) := by
    rw [hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sg, Finsupp.smul_single, smul_eq_mul, mul_one]
  -- chart simplices
  choose φ φinj φx φint using fun x : X => chart_simplex x
  let A : ∀ x, Sec (φ x) (Set.range (φ x)) := fun x => sec (φ x) _ (fun y hy => hy) (fun v v' _ h => φinj x h)
  have gen : ∀ x (w : Chains ℤ X 3), bd X 2 w ∈ In ({x}ᶜ : Set X) 2 → ∃ a : ℤ, w - a • sg (φ x) ∈ Bd x 3 := by
    intro x w hw
    have := (A x).gen mid_pos isOpen_interior interior_subset (by rw [φx]; exact φint x) (w := w) (by rw [φx]; exact hw)
    rwa [φx] at this
  have free : ∀ x (a : ℤ), a • sg (φ x) ∈ Bd x 3 → a = 0 := by
    intro x a h
    exact (A x).free mid_pos isOpen_interior interior_subset (by rw [φx]; exact φint x) (fun v => ⟨v, rfl⟩) (by rw [φx]; exact h)
  have bφ : ∀ x, bd X 2 (sg (φ x)) ∈ In ({x}ᶜ : Set X) 2 := by
    intro x
    have := bd_avoid (σ := φ x) mid_pos (fun v hv => φinj x hv)
    rwa [φx] at this
  -- near every point there is a good interior point
  have good : ∀ W : Set X, IsOpen W → W.Nonempty → ∃ i u, (∀ j, 0 < u.val j) ∧ t i u ∈ W ∧ t i u ∈ interior (Set.range (t i)) := by
    intro W hW hne
    have hd : Dense (⋃ i, interior (Set.range (t i))) :=
      dense_iUnion_interior_of_closed (fun i => (isCompact_range (t i).continuous).isClosed)
        (Set.eq_univ_of_forall fun x => by obtain ⟨i, u, h⟩ := cov x; exact Set.mem_iUnion.mpr ⟨i, u, h⟩)
    obtain ⟨y, hyW, hy⟩ := hd.inter_open_nonempty W hW hne
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    obtain ⟨v, hv⟩ := interior_subset hi
    obtain ⟨u, hu, hpos⟩ := interior_dense ((hW.inter isOpen_interior).preimage (t i).continuous)
      ⟨v, show t i v ∈ W ∩ interior (Set.range (t i)) by rw [hv]; exact ⟨hyW, hi⟩⟩
    exact ⟨i, u, hpos, hu.1, hu.2⟩
  -- at such a point the cycle is a unit multiple of the local generator
  have unit : ∀ i u, (∀ j, 0 < u.val j) → t i u ∈ interior (Set.range (t i)) →
      ∃ a : ℤ, IsUnit a ∧ z - a • sg (φ (t i u)) ∈ Bd (t i u) 3 := by
    intro i u hu hi
    let C : Set D3 := {v | ∃ j, v.val j = 0}
    have hC : IsClosed C := by
      have : C = ⋃ j, {v : D3 | v.val j = 0} := by ext v; simp [C]
      rw [this]
      exact isClosed_iUnion_of_finite fun j => isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const
    let N : Set X := interior (Set.range (t i)) ∩ (t i '' C)ᶜ
    have hN : IsOpen N := isOpen_interior.inter (hC.isCompact.image (t i).continuous).isClosed.isOpen_compl
    have pos : ∀ v, t i v ∈ N → ∀ j, 0 < v.val j := fun v hv j =>
      lt_of_le_of_ne (v.2.1 j) fun h => hv.2 ⟨v, ⟨j, h.symm⟩, rfl⟩
    have uN : t i u ∈ N := ⟨hi, by
      rintro ⟨v, ⟨j, hj⟩, hv⟩
      have := (inj i u i v hv.symm hu).2
      rw [← this] at hj
      exact (hu j).ne' hj⟩
    let B : Sec (t i) N := sec (t i) N (fun y hy => (interior_subset hy.1 : y ∈ Set.range (t i))) (fun v v' hv h => (inj i v i v' h (pos v hv)).2)
    have hbt : bd X 2 (sg (t i)) ∈ In ({t i u}ᶜ : Set X) 2 := bd_avoid hu (fun v hv => (inj i u i v hv.symm hu).2.symm)
    obtain ⟨a, ha⟩ := gen (t i u) (sg (t i)) hbt
    obtain ⟨b, hb⟩ := B.gen hu hN subset_rfl uN (bφ (t i u))
    have hab : 1 - b * a = 0 := by
      apply free (t i u)
      have h1 := Submodule.add_mem _ hb (Submodule.smul_mem _ b ha)
      convert h1 using 1
      rw [sub_smul, one_smul, smul_sub, smul_smul]; abel
    have ua : IsUnit a := IsUnit.of_mul_eq_one b (by linarith [mul_comm a b])
    have us : IsUnit (s i) := Int.isUnit_iff_abs_eq.mpr (one i)
    refine ⟨s i * a, us.mul ua, ?_⟩
    have hrest : z - s i • sg (t i) ∈ In ({t i u}ᶜ : Set X) 3 := by
      rw [hz', ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
      refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (sg_mem fun v hv => ?_)
      exact Finset.ne_of_mem_erase hl (inj i u l v (Eq.symm hv) hu).1.symm
    have h0 : z - s i • sg (t i) ∈ Bd (t i u) 3 := Submodule.mem_sup_right hrest
    have h1 := Submodule.add_mem _ h0 (Submodule.smul_mem _ (s i) ha)
    convert h1 using 1
    rw [smul_sub, smul_smul]; abel
  -- hence everywhere
  have all : ∀ x, ∃ a : ℤ, IsUnit a ∧ z - a • sg (φ x) ∈ Bd x 3 := by
    intro x
    have hzx : bd X 2 z ∈ In ({x}ᶜ : Set X) 2 := by
      have : bd X 2 z = 0 := cyc
      rw [this]; exact Submodule.zero_mem _
    obtain ⟨a, ha⟩ := gen x z hzx
    refine ⟨a, ?_, ha⟩
    obtain ⟨_, ⟨b, rfl⟩, c, hc, h⟩ := Submodule.mem_sup.mp ha
    obtain ⟨W1, o1, x1, h1⟩ := avoid_nhd hc
    obtain ⟨W2, o2, x2, h2⟩ := avoid_nhd (bφ x)
    obtain ⟨i, u, hu, hW, hint⟩ := good (W1 ∩ W2) (o1.inter o2) ⟨x, x1, x2⟩
    obtain ⟨m, um, hm⟩ := unit i u hu hint
    obtain ⟨j, hj⟩ := gen (t i u) (sg (φ x)) (h2 _ hW.2)
    have h3 : z - a • sg (φ x) ∈ Bd (t i u) 3 := by
      rw [← h]; exact Submodule.add_mem_sup ⟨_, rfl⟩ (h1 _ hW.1)
    have h4 : m - a * j = 0 := by
      apply free (t i u)
      have h5 := Submodule.sub_mem _ (Submodule.add_mem _ h3 (Submodule.smul_mem _ a hj)) hm
      convert h5 using 1
      rw [sub_smul, smul_sub, smul_smul]; abel
    rw [sub_eq_zero.mp h4] at um
    exact isUnit_of_mul_isUnit_left um
  refine ⟨cyc, fun x w hw => ?_⟩
  rw [avoids_iff] at hw
  obtain ⟨a, ua, ha⟩ := all x
  obtain ⟨c, hc⟩ := gen x w hw
  have haa : a * a = 1 := Int.isUnit_mul_self ua
  have key : ∀ a' : ℤ, (∃ b : Chains ℤ X 4, Avoids x (w - a' • z - boundary b)) ↔ w - a' • z ∈ Bd x 3 := by
    intro a'
    constructor
    · rintro ⟨b, hb⟩
      rw [avoids_iff] at hb
      exact Submodule.mem_sup.mpr ⟨_, ⟨b, rfl⟩, _, hb, by abel⟩
    · intro h
      obtain ⟨_, ⟨b, rfl⟩, f, hf, h⟩ := Submodule.mem_sup.mp h
      refine ⟨b, ?_⟩
      rw [avoids_iff, ← h, add_sub_cancel_left]
      exact hf
  have hex : w - (c * a) • z ∈ Bd x 3 := by
    have h1 := Submodule.sub_mem _ hc (Submodule.smul_mem _ (c * a) ha)
    convert h1 using 1
    rw [smul_sub, smul_smul, mul_assoc, haa, mul_one]; abel
  refine ⟨c * a, (key _).mpr hex, fun a' ha' => ?_⟩
  have h1 := Submodule.sub_mem _ hex ((key a').mp ha')
  have h2 : (a' - c * a) * a = 0 := by
    apply free x
    have h3 := Submodule.sub_mem _ h1 (Submodule.smul_mem _ (a' - c * a) ha)
    convert h3 using 1
    rw [smul_sub, smul_smul, sub_smul (a') (c * a) z]; abel
  have h3 : a' - c * a = 0 := (mul_eq_zero.mp h2).resolve_right ua.ne_zero
  linarith

end
end Fnd
end

/-- A closed signed sum of tetrahedra with embedded interiors covering a closed 3-manifold is a fundamental class. -/
theorem OMA.solution : OMA.R_mo_496403_R1.H3 := by
  intro X _ _ _ _ _ _ k t s cov inj one cyc
  exact Fnd.fundamental k t s cov inj one cyc
