import OMAReductions.R_arxiv_2502_09072_c2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_arxiv_2502_09072_c2

/-!
Proof of H2. Words are lists, and the matrices act on functions of words.
1. fused: a strand that crosses a block with geometric parameters acts on functions that are
   symmetric in the block by the explicit weight B.
2. run_rv, gw_run: the element of a reversed row projects to symmetric functions, with the weight gw.
3. rows_main, trace_top: induction over the rows gives the trace as a sum over fillings.
4. h2_main: the word is a reduced word of sigma, and the weights are the weights of the cells.
-/

namespace OMA.P_arxiv_2502_09072_c2_R1_H2

/-! ### Operators on functions of words, with words as lists -/

lemma var_ne_zero (i : ℕ) : var i ≠ 0 := by
  unfold var
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ ℚ) K)).2
    (MvPolynomial.X_ne_zero i)

lemma q_ne_zero : q ≠ 0 := var_ne_zero 0

lemma q_pow_ne_one {k : ℕ} (hk : 0 < k) : q ^ k ≠ 1 := by
  intro h
  have hpoly : (MvPolynomial.X 0 ^ k : MvPolynomial ℕ ℚ) = 1 := by
    apply IsFractionRing.injective (MvPolynomial ℕ ℚ) K
    simpa [q, var] using h
  have hev := congrArg (MvPolynomial.eval (fun _ => (2 : ℚ))) hpoly
  simp at hev
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hk.ne').ne' hev

/-- The Yang-Baxter factor at position i with ratio r, on functions of words. -/
noncomputable def yb {M : ℕ} : ℕ → K → (List (Fin M) → K) → List (Fin M) → K
  | 0, _, _, [] => 0
  | 0, _, _, [_] => 0
  | 0, r, v, a :: b :: l =>
      if a = b then (q * r - 1) * v (a :: b :: l)
      else if b < a then q * (r - 1) * v (b :: a :: l) + (q - 1) * v (a :: b :: l)
      else (r - 1) * v (b :: a :: l) + (q - 1) * r * v (a :: b :: l)
  | _ + 1, _, _, [] => 0
  | i + 1, r, v, a :: l => yb i r (fun l => v (a :: l)) l

def swp {α : Type} : ℕ → List α → List α
  | 0, [] => []
  | 0, [a] => [a]
  | 0, a :: b :: l => b :: a :: l
  | _ + 1, [] => []
  | i + 1, a :: l => a :: swp i l

lemma swp_length {α : Type} (i : ℕ) (l : List α) : (swp i l).length = l.length := by
  induction i generalizing l with
  | zero => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [swp]
  | succ i ih => rcases l with _ | ⟨a, l⟩ <;> simp [swp, ih]

lemma swp_perm {α : Type} (i : ℕ) (l : List α) : (swp i l).Perm l := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [swp]
    · simp [swp]
    · exact List.Perm.swap a b l
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp [swp]
    · exact (ih l).cons a

lemma swp_append {α : Type} (i : ℕ) (l m : List α) (h : i + 1 < l.length) :
    swp i (l ++ m) = swp i l ++ m := by
  induction i generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp at h
    · simp [swp]
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at h
    · simp [swp, ih l (by simpa using h)]

lemma yb_congr {M : ℕ} (i : ℕ) (r : K) (v v' : List (Fin M) → K) (l : List (Fin M))
    (h : ∀ l', l'.length = l.length → v l' = v' l') : yb i r v l = yb i r v' l := by
  induction i generalizing l v v' with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · rfl
    · rfl
    · simp only [yb]; rw [h (a :: b :: l) rfl, h (b :: a :: l) rfl]
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · rfl
    · simp only [yb]
      exact ih _ _ _ (fun l' hl' => h _ (by simp [hl']))

lemma yb_sum {M : ℕ} {ι : Type} (s : Finset ι) (i : ℕ) (r : K) (c : ι → K)
    (v : ι → List (Fin M) → K) (l : List (Fin M)) :
    yb i r (fun l => ∑ x ∈ s, c x * v x l) l = ∑ x ∈ s, c x * yb i r (v x) l := by
  induction i generalizing l v with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [yb]
    · simp [yb]
    · simp only [yb]
      split_ifs
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp [yb]
    · simp only [yb]; exact ih _ _

lemma yb_append {M : ℕ} (i : ℕ) (r : K) (v : List (Fin M) → K) (l m : List (Fin M))
    (h : i + 1 < l.length) : yb i r v (l ++ m) = yb i r (fun l => v (l ++ m)) l := by
  induction i generalizing l v with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp at h
    · simp [yb]
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at h
    · simp only [yb, List.cons_append]; exact ih _ _ (by simpa using h)

/-- A function of the multiset of letters is an eigenvector. -/
lemma yb_sym {M : ℕ} (i : ℕ) (r : K) (φ : Multiset (Fin M) → K) (l : List (Fin M))
    (h : i + 1 < l.length) : yb i r (fun l => φ l) l = (q * r - 1) * φ l := by
  induction i generalizing l φ with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp at h
    · have hs : ((b :: a :: l : List (Fin M)) : Multiset (Fin M)) = (a :: b :: l : List (Fin M)) :=
        Multiset.coe_eq_coe.2 (List.Perm.swap a b l)
      simp only [yb, hs]
      split_ifs <;> ring
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at h
    · simp only [yb]
      exact ih (fun m => φ (a ::ₘ m)) l (by simpa using h)

section run
variable (u : ℕ → K)

noncomputable def rat (i : ℕ) (σ : List ℕ) : K := u (σ.getD (i + 1) 0) / u (σ.getD i 0)

/-- The Yang-Baxter element of a word, first letter first, from the state σ. -/
noncomputable def run {M : ℕ} : List ℕ → List ℕ → (List (Fin M) → K) → List (Fin M) → K
  | [], _, v => v
  | i :: w, σ, v => run w (swp i σ) (yb i (rat u i σ) v)

def fin : List ℕ → List ℕ → List ℕ
  | [], σ => σ
  | i :: w, σ => fin w (swp i σ)

/-- Every step of the word is at an ascent. -/
def good : List ℕ → List ℕ → Prop
  | [], _ => True
  | i :: w, σ => (i + 1 < σ.length ∧ σ.getD i 0 < σ.getD (i + 1) 0) ∧ good w (swp i σ)

/-- All positions of the word are in the list of length n. -/
def bd (n : ℕ) (w : List ℕ) : Prop := ∀ i ∈ w, i + 1 < n

lemma good_bd (w σ : List ℕ) (h : good w σ) : bd σ.length w := by
  induction w generalizing σ with
  | nil => intro i hi; simp at hi
  | cons i w ih =>
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact h.1.1
    · have := ih _ h.2 j hj; rwa [swp_length] at this

lemma fin_append (w w' σ : List ℕ) : fin (w ++ w') σ = fin w' (fin w σ) := by
  induction w generalizing σ with
  | nil => rfl
  | cons i w ih => simp [fin, ih]

lemma fin_length (w σ : List ℕ) : (fin w σ).length = σ.length := by
  induction w generalizing σ with
  | nil => rfl
  | cons i w ih => simp [fin, ih, swp_length]

lemma fin_perm (w σ : List ℕ) : (fin w σ).Perm σ := by
  induction w generalizing σ with
  | nil => exact List.Perm.refl _
  | cons i w ih => exact (ih _).trans (swp_perm i σ)

lemma good_append (w w' σ : List ℕ) : good (w ++ w') σ ↔ good w σ ∧ good w' (fin w σ) := by
  induction w generalizing σ with
  | nil => simp [good, fin]
  | cons i w ih => simp [good, fin, ih, and_assoc]

lemma run_append {M : ℕ} (w w' σ : List ℕ) (v : List (Fin M) → K) :
    run u (w ++ w') σ v = run u w' (fin w σ) (run u w σ v) := by
  induction w generalizing σ v with
  | nil => rfl
  | cons i w ih => simp [fin, run, ih]

lemma run_congr {M : ℕ} (w σ : List ℕ) (v v' : List (Fin M) → K) (l : List (Fin M))
    (h : ∀ l', l'.length = l.length → v l' = v' l') : run u w σ v l = run u w σ v' l := by
  induction w generalizing σ v v' with
  | nil => exact h l rfl
  | cons i w ih =>
    exact ih _ _ _ (fun l' hl' => yb_congr _ _ _ _ _ (fun l'' hl'' => h _ (hl''.trans hl')))

lemma run_sum {M : ℕ} {ι : Type} (s : Finset ι) (w σ : List ℕ) (c : ι → K)
    (v : ι → List (Fin M) → K) (l : List (Fin M)) :
    run u w σ (fun l => ∑ x ∈ s, c x * v x l) l = ∑ x ∈ s, c x * run u w σ (v x) l := by
  induction w generalizing σ v with
  | nil => rfl
  | cons i w ih =>
    simp only [run]
    rw [← ih]
    congr 1
    funext l'
    exact yb_sum _ _ _ _ _ _

lemma run_mul {M : ℕ} (w σ : List ℕ) (c : K) (v : List (Fin M) → K) (l : List (Fin M)) :
    run u w σ (fun l => c * v l) l = c * run u w σ v l := by
  have := run_sum u ({()} : Finset Unit) w σ (fun _ => c) (fun _ => v) l
  simpa using this

lemma rat_append (i : ℕ) (σ τ : List ℕ) (h : i + 1 < σ.length) :
    rat u i (σ ++ τ) = rat u i σ := by
  unfold rat
  rw [List.getD_append _ _ _ _ h, List.getD_append _ _ _ _ (by omega)]

lemma run_suffix {M : ℕ} (w σ τ : List ℕ) (hw : bd σ.length w) (v : List (Fin M) → K)
    (l m : List (Fin M)) (hl : l.length = σ.length) :
    run u w (σ ++ τ) v (l ++ m) = run u w σ (fun l => v (l ++ m)) l := by
  induction w generalizing σ v with
  | nil => rfl
  | cons i w ih =>
    have hi := hw i (by simp)
    simp only [run]
    rw [rat_append u i σ τ hi, swp_append i σ τ hi, ih (swp i σ)
      (by rw [swp_length]; exact fun j hj => hw j (by simp [hj])) _ (by rw [swp_length, hl])]
    apply run_congr
    intro l' hl'
    exact yb_append _ _ _ _ _ (by omega)

lemma fin_suffix (w σ τ : List ℕ) (hw : bd σ.length w) : fin w (σ ++ τ) = fin w σ ++ τ := by
  induction w generalizing σ with
  | nil => rfl
  | cons i w ih =>
    have hi := hw i (by simp)
    simp only [fin]
    rw [swp_append i σ τ hi, ih (swp i σ) (by rw [swp_length]; exact fun j hj => hw j (by simp [hj]))]

lemma good_suffix (w σ τ : List ℕ) (h : good w σ) : good w (σ ++ τ) := by
  induction w generalizing σ with
  | nil => trivial
  | cons i w ih =>
    have hi := h.1.1
    refine ⟨⟨by simp; omega, ?_⟩, ?_⟩
    · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]; exact h.1.2
    · rw [swp_append i σ τ hi]; exact ih _ h.2

lemma run_shift1 {M : ℕ} (w σ : List ℕ) (x : ℕ) (v : List (Fin M) → K) (a : Fin M)
    (l : List (Fin M)) :
    run u (w.map (· + 1)) (x :: σ) v (a :: l) = run u w σ (fun l => v (a :: l)) l := by
  induction w generalizing σ v with
  | nil => rfl
  | cons i w ih =>
    simp only [run, List.map_cons, swp]
    rw [ih]
    simp [rat, yb]

lemma map_add_succ (w : List ℕ) (k : ℕ) : w.map (· + (k + 1)) = (w.map (· + k)).map (· + 1) := by
  simp [List.map_map, Function.comp_def, add_assoc]

lemma run_shift {M : ℕ} (w p σ : List ℕ) (v : List (Fin M) → K) (a l : List (Fin M)) (k : ℕ)
    (hp : p.length = k) (ha : a.length = k) :
    run u (w.map (· + k)) (p ++ σ) v (a ++ l) = run u w σ (fun l => v (a ++ l)) l := by
  induction k generalizing p a v with
  | zero =>
    rw [List.length_eq_zero_iff] at hp ha; subst hp ha; simp
  | succ k ih =>
    rcases p with _ | ⟨x, p⟩
    · simp at hp
    rcases a with _ | ⟨b, a⟩
    · simp at ha
    rw [map_add_succ, List.cons_append, List.cons_append, run_shift1,
      ih p _ a (by simpa using hp) (by simpa using ha)]
    rfl

lemma fin_shift (w p σ : List ℕ) (k : ℕ) (hp : p.length = k) :
    fin (w.map (· + k)) (p ++ σ) = p ++ fin w σ := by
  have h1 : ∀ (w σ : List ℕ) (x : ℕ), fin (w.map (· + 1)) (x :: σ) = x :: fin w σ := by
    intro w
    induction w with
    | nil => intro σ x; rfl
    | cons i w ih => intro σ x; simp only [List.map_cons, fin, swp]; rw [ih]
  induction k generalizing p with
  | zero => rw [List.length_eq_zero_iff] at hp; subst hp; simp
  | succ k ih =>
    rcases p with _ | ⟨x, p⟩
    · simp at hp
    rw [map_add_succ, List.cons_append, h1, ih p (by simpa using hp), List.cons_append]

lemma good_shift (w p σ : List ℕ) (k : ℕ) (hp : p.length = k) (h : good w σ) :
    good (w.map (· + k)) (p ++ σ) := by
  have h1 : ∀ (w σ : List ℕ) (x : ℕ), good w σ → good (w.map (· + 1)) (x :: σ) := by
    intro w
    induction w with
    | nil => intro σ x _; trivial
    | cons i w ih =>
      intro σ x h
      refine ⟨⟨by simpa using h.1.1, by simpa using h.1.2⟩, ?_⟩
      exact ih _ x h.2
  induction k generalizing p with
  | zero => rw [List.length_eq_zero_iff] at hp; subst hp; simpa using h
  | succ k ih =>
    rcases p with _ | ⟨x, p⟩
    · simp at hp
    rw [map_add_succ, List.cons_append]
    exact h1 _ _ x (ih p (by simpa using hp))

/-- The scalar of a word on functions of the multiset. -/
noncomputable def triv : List ℕ → List ℕ → K
  | [], _ => 1
  | i :: w, σ => (q * rat u i σ - 1) * triv w (swp i σ)

lemma run_sym {M : ℕ} (w σ : List ℕ) (hw : bd σ.length w) (φ : Multiset (Fin M) → K)
    (l : List (Fin M)) (hl : l.length = σ.length) :
    run u w σ (fun l => φ l) l = triv u w σ * φ l := by
  induction w generalizing σ with
  | nil => simp [run, triv]
  | cons i w ih =>
    have hi := hw i (by simp)
    simp only [run, triv]
    rw [run_congr u w _ _ (fun l : List (Fin M) => (q * rat u i σ - 1) * φ l) l
      (fun l' hl' => yb_sym i _ φ l' (by omega)), run_mul,
      ih (swp i σ) (by rw [swp_length]; exact fun j hj => hw j (by simp [hj])) (by rw [swp_length, hl])]
    ring

lemma triv_ne_zero (w σ : List ℕ) (h : good w σ)
    (hu : ∀ a ∈ σ, ∀ b ∈ σ, a < b → q * (u b / u a) ≠ 1) : triv u w σ ≠ 0 := by
  induction w generalizing σ with
  | nil => simp [triv]
  | cons i w ih =>
    have hi := h.1.1
    refine mul_ne_zero (sub_ne_zero.2 ?_) (ih _ h.2 ?_)
    · refine hu _ ?_ _ ?_ h.1.2
      · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      · rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    · intro a ha b hb
      exact hu a ((swp_perm i σ).mem_iff.1 ha) b ((swp_perm i σ).mem_iff.1 hb)

/-! ### The fused strand operator -/

/-- The word that moves the letter at position k to position 0. -/
def dsc : ℕ → List ℕ
  | 0 => []
  | k + 1 => (dsc k).map (· + 1) ++ [0]

lemma dsc_bd (k : ℕ) : bd (k + 1) (dsc k) := by
  induction k with
  | zero => intro i hi; simp [dsc] at hi
  | succ k ih =>
    intro i hi
    simp only [dsc, List.mem_append, List.mem_map, List.mem_singleton] at hi
    rcases hi with ⟨j, hj, rfl⟩ | rfl
    · have := ih j hj; omega
    · omega

lemma dsc_fin (ps : List ℕ) (t : ℕ) : fin (dsc ps.length) (ps ++ [t]) = t :: ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have := fin_shift (dsc ps.length) [p] (ps ++ [t]) 1 rfl
    simp only [List.length_cons, dsc, fin_append, List.cons_append]
    simp only [List.cons_append, List.nil_append] at this
    rw [this, ih]; rfl

lemma dsc_good (ps : List ℕ) (t : ℕ) (h : ∀ p ∈ ps, p < t) :
    good (dsc ps.length) (ps ++ [t]) := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    have h1 := good_shift (dsc ps.length) [p] (ps ++ [t]) 1 rfl (ih fun p hp => h p (by simp [hp]))
    have h2 := fin_shift (dsc ps.length) [p] (ps ++ [t]) 1 rfl
    simp only [List.length_cons, dsc, good_append, List.cons_append]
    simp only [List.cons_append, List.nil_append] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, dsc_fin]
    exact ⟨⟨by simp, by simpa using h p (by simp)⟩, trivial⟩

/-- The states in a block have the parameters q^(k-1) c, ..., q c, c. -/
def blk (c : K) : List ℕ → Prop
  | [] => True
  | p :: ps => u p = q ^ ps.length * c ∧ blk c ps

/-- The transition weight. The block contains y after the step, the strand changes from c to d. -/
noncomputable def B {M : ℕ} (r : K) (y : Multiset (Fin M)) (c d : Fin M) : K :=
  q ^ (y.countP (· < c)) *
    (if d = c then 1 - q * q ^ (y.count c) * r
     else if c < d then 1 - q ^ (y.count c)
     else q * r * (1 - q ^ (y.count c)))

noncomputable def Lp (x : K) (k : ℕ) : K := (1 - q * x)⁻¹ * ∏ i ∈ Finset.range k, (q * (x / q ^ i) - 1)

lemma yb0_gen {F : Type} [Field F] {M : ℕ} (q r P E : F) (hq : q ≠ 0) (c d e : Fin M) :
    (if d = e then (q * r - 1) * (P * (if e = c then 1 - q * E * r else if c < e then 1 - E else q * r * (1 - E)))
      else if e < d then q * (r - 1) * (P * (if d = c then 1 - q * E * r else if c < d then 1 - E else q * r * (1 - E)))
        + (q - 1) * (P * (if e = c then 1 - q * E * r else if c < e then 1 - E else q * r * (1 - E)))
      else (r - 1) * (P * (if d = c then 1 - q * E * r else if c < d then 1 - E else q * r * (1 - E)))
        + (q - 1) * r * (P * (if e = c then 1 - q * E * r else if c < e then 1 - E else q * r * (1 - E)))) =
      (q * r - 1) * ((if e < c then P * q else P) *
        (if d = c then 1 - q * (if c = e then E * q else E) * (r / q)
          else if c < d then 1 - (if c = e then E * q else E)
          else q * (r / q) * (1 - (if c = e then E * q else E)))) := by
  have hr : q * (r / q) = r := by field_simp
  have hr2 : ∀ z : F, q * z * (r / q) = z * r := fun z => by field_simp
  rw [hr, hr2]
  rcases lt_trichotomy d e with h | h | h
  · rw [if_neg h.ne, if_neg h.not_gt]
    rcases lt_trichotomy c d with h1 | h1 | h1
    · have h2 := h1.trans h
      simp only [h1, h2, h1.ne', h2.ne', h2.ne, h2.not_gt, if_true, if_false]; ring
    · subst h1
      simp only [h, h.ne', h.ne, h.not_gt, if_true, if_false]; ring
    · rcases lt_trichotomy c e with h2 | h2 | h2
      · simp only [h1.not_gt, h2, h1.ne, h2.ne', h2.ne, h2.not_gt, if_true, if_false]; ring
      · subst h2
        simp only [h1.not_gt, h1.ne, lt_irrefl, if_true, if_false]; ring
      · simp only [h1.not_gt, h2, h1.ne, h2.ne', h2.ne, h2.not_gt, if_true, if_false]; ring
  · subst h
    rw [if_pos rfl]
    rcases lt_trichotomy c d with h1 | h1 | h1
    · simp only [h1, h1.ne', h1.ne, h1.not_gt, if_true, if_false]
    · subst h1
      simp only [lt_irrefl, if_true, if_false]; ring
    · simp only [h1, h1.ne', h1.ne, h1.not_gt, if_true, if_false]; ring
  · rw [if_neg h.ne', if_pos h]
    rcases lt_trichotomy c e with h1 | h1 | h1
    · have h2 := h1.trans h
      simp only [h1, h2, h1.ne', h2.ne', h1.ne, h1.not_gt, if_true, if_false]; ring
    · subst h1
      simp only [h, h.ne', h.ne, lt_irrefl, if_true, if_false]; ring
    · rcases lt_trichotomy c d with h2 | h2 | h2
      · simp only [h1, h1.not_gt, h2, h1.ne, h2.ne', h1.ne', h2.not_gt, if_true, if_false]; ring
      · subst h2
        simp only [h1, h1.not_gt, h1.ne, h1.ne', if_true, if_false]; ring
      · simp only [h1, h1.not_gt, h2, h1.ne, h2.ne, h1.ne', h2.not_gt, if_true, if_false]; ring

lemma yb0_B {M : ℕ} (r : K) (y : Multiset (Fin M)) (c d e : Fin M) :
    (if d = e then (q * r - 1) * B r y c e
      else if e < d then q * (r - 1) * B r y c d + (q - 1) * B r y c e
      else (r - 1) * B r y c d + (q - 1) * r * B r y c e) =
      (q * r - 1) * B (r / q) (e ::ₘ y) c d := by
  have h := yb0_gen q r (q ^ (y.countP (· < c))) (q ^ (y.count c)) q_ne_zero c d e
  have h1 : q ^ ((e ::ₘ y).countP (· < c)) =
      if e < c then q ^ (y.countP (· < c)) * q else q ^ (y.countP (· < c)) := by
    rw [Multiset.countP_cons]; split_ifs <;> simp [pow_succ]
  have h2 : q ^ ((e ::ₘ y).count c) =
      if c = e then q ^ (y.count c) * q else q ^ (y.count c) := by
    rw [Multiset.count_cons]; split_ifs <;> simp [pow_succ]
  unfold B
  rw [h1, h2]
  exact h

lemma fused {M : ℕ} (cb : K) (hcb : cb ≠ 0) (t : ℕ) (hx : q * (u t / cb) ≠ 1) :
    ∀ (ps : List ℕ), blk u cb ps → ∀ (φ : Multiset (Fin M) → K) (g : Fin M → K)
      (v : List (Fin M) → K),
      (∀ (y : List (Fin M)) (c : Fin M), y.length = ps.length → v (y ++ [c]) = φ y * g c) →
      ∀ (d : Fin M) (y : List (Fin M)), y.length = ps.length →
        run u (dsc ps.length) (ps ++ [t]) v (d :: y) =
          Lp (u t / cb) ps.length *
            ∑ c, φ ((d ::ₘ (y : Multiset (Fin M))).erase c) *
              B (u t / cb / q ^ ps.length) (y : Multiset (Fin M)) c d * g c := by
  intro ps
  induction ps with
  | nil =>
    intro _ φ g v hv d y hy
    have : y = [] := by simpa using hy
    subst this
    have h1 := hv [] d rfl
    simp only [List.nil_append] at h1
    simp only [List.length_nil, dsc, run, h1, Lp, Finset.range_zero, Finset.prod_empty, mul_one, pow_zero, div_one]
    rw [Finset.sum_eq_single d]
    · have h2 : (1 - q * (u t / cb)) ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      have h3 : ∀ a b X : K, X ≠ 0 → a * b = X⁻¹ * (a * X * b) := fun a b X hX => by
        rw [mul_right_comm, mul_comm (a * b) X, inv_mul_cancel_left₀ hX]
      have h4 : B (u t / cb) ((([] : List (Fin M))) : Multiset (Fin M)) d d = 1 - q * (u t / cb) := by
        simp [B]
      rw [h4]
      simpa using h3 (φ 0) (g d) _ h2
    · intro c _ hc
      simp [B, Ne.symm hc]
    · simp
  | cons p ps ih =>
    intro hb φ g v hv d y hy
    rcases y with _ | ⟨e, y⟩
    · simp at hy
    have hy' : y.length = ps.length := by simpa using hy
    have hfin := fin_shift (dsc ps.length) [p] (ps ++ [t]) 1 rfl
    simp only [List.cons_append, List.nil_append] at hfin
    simp only [List.length_cons, dsc, run_append, List.cons_append]
    rw [hfin, dsc_fin]
    have key : ∀ (a b : Fin M), run u ((dsc ps.length).map (· + 1)) (p :: (ps ++ [t])) v (a :: b :: y) =
        Lp (u t / cb) ps.length * ∑ c, φ ((a ::ₘ b ::ₘ (y : Multiset (Fin M))).erase c) *
              B (u t / cb / q ^ ps.length) (y : Multiset (Fin M)) c b * g c := by
      intro a b
      rw [run_shift1]
      rw [ih hb.2 (fun m => φ (a ::ₘ m)) g (fun l => v (a :: l))
        (fun y c hy => by simpa using hv (a :: y) c (by simp [hy])) b y hy']
      congr 1
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c ∈ (b ::ₘ (y : Multiset (Fin M)))
      · rw [Multiset.erase_cons_tail_of_mem hc]
      · have h0 : (y : Multiset (Fin M)).count c = 0 := by
          rw [Multiset.count_eq_zero]; exact fun h => hc (Multiset.mem_cons_of_mem h)
        have hbc : b ≠ c := fun h => hc (by simp [h])
        simp [B, h0, hbc]
    simp only [run, yb]
    rw [key, key]
    have hrat : rat u 0 (p :: t :: ps) = u t / cb / q ^ ps.length := by
      simp only [rat, List.getD_cons_succ, List.getD_cons_zero, hb.1]
      have := pow_ne_zero ps.length q_ne_zero
      field_simp
    rw [hrat]
    set r := u t / cb / q ^ ps.length with hr
    have hLp : Lp (u t / cb) (ps.length + 1) = Lp (u t / cb) ps.length * (q * r - 1) := by
      simp [Lp, Finset.prod_range_succ, hr, mul_assoc]
    have hr' : u t / cb / q ^ (ps.length + 1) = r / q := by rw [hr, pow_succ, div_div _ _ q]
    rw [hLp, hr', mul_assoc (Lp (u t / cb) ps.length)]
    have hcomm : ∀ c, φ ((e ::ₘ d ::ₘ (y : Multiset (Fin M))).erase c) =
        φ ((d ::ₘ e ::ₘ (y : Multiset (Fin M))).erase c) := fun c => by rw [Multiset.cons_swap]
    simp only [hcomm]
    have hB := fun c => yb0_B r (y : Multiset (Fin M)) c d e
    rw [← Multiset.cons_coe]
    by_cases h1 : d = e
    · simp only [if_pos h1] at hB ⊢
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      linear_combination (φ ((d ::ₘ e ::ₘ (y : Multiset (Fin M))).erase c) * g c) * hB c
    · by_cases h2 : e < d
      · simp only [if_neg h1, if_pos h2] at hB ⊢
        rw [mul_left_comm, mul_left_comm (q - 1), ← mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        linear_combination (φ ((d ::ₘ e ::ₘ (y : Multiset (Fin M))).erase c) * g c) * hB c
      · simp only [if_neg h1, if_neg h2] at hB ⊢
        rw [mul_left_comm, mul_left_comm ((q - 1) * r), ← mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        linear_combination (φ ((d ::ₘ e ::ₘ (y : Multiset (Fin M))).erase c) * g c) * hB c

end run

/-! ### Sums over words -/

noncomputable def sumW {M : ℕ} (k : ℕ) (f : List (Fin M) → K) : K :=
  ∑ w : Fin k → Fin M, f (List.ofFn w)

lemma sumW_zero {M : ℕ} (f : List (Fin M) → K) : sumW 0 f = f [] := by
  simp [sumW]

lemma sumW_succ {M : ℕ} (k : ℕ) (f : List (Fin M) → K) :
    sumW (k + 1) f = ∑ a, sumW k (fun l => f (a :: l)) := by
  unfold sumW
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin M)).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv, List.ofFn_succ]

lemma sumW_add {M : ℕ} (a b : ℕ) (f : List (Fin M) → K) :
    sumW (a + b) f = sumW a (fun x => sumW b (fun y => f (x ++ y))) := by
  induction a generalizing f with
  | zero => simp [sumW_zero]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, sumW_succ, sumW_succ]
    exact Finset.sum_congr rfl fun c _ => by rw [ih]; rfl

lemma sumW_congr {M : ℕ} {k : ℕ} {f g : List (Fin M) → K} (h : ∀ l, l.length = k → f l = g l) :
    sumW k f = sumW k g := Finset.sum_congr rfl fun _ _ => h _ (by simp)

lemma sumW_mul {M : ℕ} (k : ℕ) (c : K) (f : List (Fin M) → K) :
    sumW k (fun l => c * f l) = c * sumW k f := (Finset.mul_sum _ _ _).symm

lemma sumW_sum {M : ℕ} {ι : Type} (s : Finset ι) (k : ℕ) (f : ι → List (Fin M) → K) :
    sumW k (fun l => ∑ i ∈ s, f i l) = ∑ i ∈ s, sumW k (f i) := Finset.sum_comm

lemma sumW_comm {M : ℕ} (k k' : ℕ) (f : List (Fin M) → List (Fin M) → K) :
    sumW k (fun x => sumW k' (fun y => f x y)) = sumW k' (fun y => sumW k (fun x => f x y)) :=
  Finset.sum_comm

lemma sumW_single {M : ℕ} (k : ℕ) (f : List (Fin M) → K) (l : List (Fin M)) (hl : l.length = k) :
    sumW k (fun x => f x * if l = x then 1 else 0) = f l := by
  subst hl
  unfold sumW
  rw [Finset.sum_eq_single (fun i => l.get i)]
  · simp
  · intro w _ hw
    show f (List.ofFn w) * (if l = List.ofFn w then 1 else 0) = 0
    rw [if_neg, mul_zero]
    intro h
    apply hw
    apply List.ofFn_injective
    rw [← h]; simp
  · simp

section run2
variable (u : ℕ → K)

lemma run_sumW {M : ℕ} (k : ℕ) (w σ : List ℕ) (c : List (Fin M) → K)
    (v : List (Fin M) → List (Fin M) → K) (l : List (Fin M)) :
    run u w σ (fun l => sumW k (fun x => c x * v x l)) l = sumW k (fun x => c x * run u w σ (v x) l) :=
  run_sum u Finset.univ w σ (fun x => c (List.ofFn x)) (fun x => v (List.ofFn x)) l

/-! ### The row symmetrizer -/

/-- The word that reverses the first k positions. -/
def rv : ℕ → List ℕ
  | 0 => []
  | k + 1 => rv k ++ dsc k

lemma rv_bd (k : ℕ) : bd k (rv k) := by
  induction k with
  | zero => intro i hi; simp [rv] at hi
  | succ k ih =>
    intro i hi
    rcases List.mem_append.1 hi with h | h
    · have := ih i h; omega
    · exact dsc_bd k i h

/-- The states of a row, reversed. -/
def rr (s k : ℕ) : List ℕ := (List.range' s k).reverse

@[simp] lemma rr_length (s k : ℕ) : (rr s k).length = k := by simp [rr]

lemma rr_succ (s k : ℕ) : rr s (k + 1) = (s + k) :: rr s k := by
  simp [rr, List.range'_concat]

lemma mem_rr {s k x : ℕ} : x ∈ rr s k ↔ s ≤ x ∧ x < s + k := by
  simp [rr, List.mem_range'_1]

lemma rv_fin (s k : ℕ) : fin (rv k) (List.range' s k) = rr s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := rv_bd k
    rw [rv, fin_append, List.range'_concat, fin_suffix _ _ _ (by simpa using h1), ih, rr_succ]
    have := dsc_fin (rr s k) (s + 1 * k)
    rw [rr_length] at this
    rw [this, one_mul]

lemma rv_good (s k : ℕ) : good (rv k) (List.range' s k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have h1 := rv_bd k
    rw [rv, good_append, List.range'_concat]
    refine ⟨good_suffix _ _ _ ih, ?_⟩
    rw [fin_suffix _ _ _ (by simpa using h1), rv_fin]
    have := dsc_good (rr s k) (s + 1 * k) (fun p hp => by have := mem_rr.1 hp; omega)
    rwa [rr_length] at this

/-- The weight of a word, read from the left, after the letters y. -/
noncomputable def gw {M : ℕ} : Multiset (Fin M) → List (Fin M) → K
  | _, [] => 1
  | y, c :: l => q ^ (y.countP (· < c)) * (1 - q * q ^ (y.count c)) * gw (c ::ₘ y) l

lemma gw_snoc {M : ℕ} (y : Multiset (Fin M)) (l : List (Fin M)) (c : Fin M) :
    gw y (l ++ [c]) = gw y l *
      (q ^ ((y + l).countP (· < c)) * (1 - q * q ^ ((y + (l : Multiset (Fin M))).count c))) := by
  induction l generalizing y with
  | nil => simp [gw]
  | cons a l ih =>
    have h : (a ::ₘ y) + (l : Multiset (Fin M)) = y + ((a :: l : List (Fin M)) : Multiset (Fin M)) := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    simp only [List.cons_append, gw, ih, h, mul_assoc]

noncomputable def Gc : ℕ → K
  | 0 => 1
  | k + 1 => Gc k * Lp (q ^ k) k

lemma Lp_ne_zero (x : K) (k : ℕ) (h : ∀ z : ℤ, q ^ z * x ≠ 1) : Lp x k ≠ 0 := by
  unfold Lp
  refine mul_ne_zero (inv_ne_zero (sub_ne_zero.2 (Ne.symm ?_))) (Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 ?_)
  · simpa using h 1
  · have := h (1 - i)
    rw [zpow_sub₀ q_ne_zero, zpow_one, zpow_natCast] at this
    intro h2; apply this; rw [← h2]; ring

lemma Gc_ne_zero (k : ℕ) : Gc k ≠ 0 := by
  induction k with
  | zero => simp [Gc]
  | succ k ih =>
    refine mul_ne_zero ih ?_
    unfold Lp
    refine mul_ne_zero (inv_ne_zero (sub_ne_zero.2 (Ne.symm ?_))) (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 ?_)
    · rw [← pow_succ']; exact q_pow_ne_one (Nat.succ_pos k)
    · have hi' := Finset.mem_range.1 hi
      have : q * (q ^ k / q ^ i) = q ^ (k - i + 1) := by
        rw [pow_succ', pow_sub₀ _ q_ne_zero hi'.le]; rfl
      rw [this]; exact q_pow_ne_one (Nat.succ_pos _)

lemma rr_blk (s k : ℕ) (c : K) (hu : ∀ j < k, u (s + j) = q ^ j * c) : blk u c (rr s k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [rr_succ]
    exact ⟨by rw [rr_length]; exact hu k (by omega), ih fun j hj => hu j (by omega)⟩

lemma B_one {M : ℕ} (m : Multiset (Fin M)) (c d : Fin M) (hd : d ∈ c ::ₘ m) :
    B 1 ((c ::ₘ m).erase d) c d = q ^ (m.countP (· < c)) * (1 - q * q ^ (m.count c)) := by
  unfold B
  rcases lt_trichotomy d c with h | h | h
  · have hdm : d ∈ m := by
      rcases Multiset.mem_cons.1 hd with h1 | h1
      · exact absurd h1 h.ne
      · exact h1
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hdm
    rw [Multiset.cons_swap, Multiset.erase_cons_head]
    simp only [if_neg h.ne, if_neg h.not_gt, Multiset.countP_cons, Multiset.count_cons, h, lt_irrefl, h.ne', if_true, if_false]
    simp only [pow_succ, pow_zero, add_zero]
    ring
  · subst h
    rw [Multiset.erase_cons_head]; simp
  · have hdm : d ∈ m := by
      rcases Multiset.mem_cons.1 hd with h1 | h1
      · exact absurd h1 h.ne'
      · exact h1
    obtain ⟨m', rfl⟩ := Multiset.exists_cons_of_mem hdm
    rw [Multiset.cons_swap, Multiset.erase_cons_head]
    simp only [if_neg h.ne', if_pos h, Multiset.countP_cons, Multiset.count_cons, h.not_gt, lt_irrefl, h.ne, if_true, if_false]
    simp only [pow_succ, pow_zero, add_zero]
    ring

open Classical in
/-- The row symmetrizer on a single word. -/
lemma run_rv {M : ℕ} (s : ℕ) (c : K) (hc : c ≠ 0) (k : ℕ) (hu : ∀ j < k, u (s + j) = q ^ j * c) :
    ∀ (z l : List (Fin M)), z.length = k → l.length = k →
      run u (rv k) (List.range' s k) (fun l => if l = z then 1 else 0) l =
        if (l : Multiset (Fin M)) = z then Gc k * gw 0 z else 0 := by
  induction k with
  | zero =>
    intro z l hz hl
    rw [List.length_eq_zero_iff] at hz hl; subst hz hl
    simp [rv, run, Gc, gw]
  | succ k ih =>
    intro z l hz hl
    obtain ⟨z, a, rfl⟩ : ∃ z' a, z = z' ++ [a] :=
      ⟨z.dropLast, z.getLast (by rintro rfl; simp at hz), (List.dropLast_append_getLast _).symm⟩
    have hz' : z.length = k := by simpa using hz
    rcases l with _ | ⟨d, y⟩
    · simp at hl
    have hy : y.length = k := by simpa using hl
    have h1 := rv_bd k
    rw [rv, run_append, List.range'_concat, fin_suffix _ _ _ (by simpa using h1), rv_fin, one_mul]
    have hut : u (s + k) / c = q ^ k := by rw [hu k (by omega), mul_div_assoc, div_self hc, mul_one]
    have hf := fused u c hc (s + k) (by rw [hut, ← pow_succ']; exact q_pow_ne_one (Nat.succ_pos k))
      (rr s k) (rr_blk u s k c fun j hj => hu j (by omega))
      (fun m => if m = (z : Multiset (Fin M)) then Gc k * gw 0 z else 0)
      (fun b => if b = a then 1 else 0)
      (run u (rv k) (List.range' s k ++ [s + k]) (fun l => if l = z ++ [a] then 1 else 0))
      (by
        intro y b hy
        rw [rr_length] at hy
        rw [run_suffix u _ _ _ (by simpa using h1) _ _ _ (by simpa using hy)]
        have : (fun l : List (Fin M) => (if l ++ [b] = z ++ [a] then (1 : K) else 0)) =
            fun l => (if b = a then 1 else 0) * (if l = z then 1 else 0) := by
          funext l
          by_cases h1 : l = z <;> by_cases h2 : b = a <;> simp [h1, h2]
        rw [this, run_mul, ih (fun j hj => hu j (by omega)) z y hz' hy, mul_comm])
      d y (by simpa using hy)
    rw [rr_length] at hf
    rw [hf, hut, div_self (pow_ne_zero _ q_ne_zero), Finset.sum_eq_single a]
    · rw [if_pos rfl, mul_one]
      have hm : (((z ++ [a] : List (Fin M))) : Multiset (Fin M)) = a ::ₘ (z : Multiset (Fin M)) := by
        rw [← Multiset.coe_add, Multiset.coe_singleton, add_comm, Multiset.singleton_add]
      rw [hm, ← Multiset.cons_coe]
      by_cases hN : d ::ₘ (y : Multiset (Fin M)) = a ::ₘ (z : Multiset (Fin M))
      · rw [if_pos hN, hN, Multiset.erase_cons_head, if_pos rfl, gw_snoc, zero_add]
        have hy2 : (y : Multiset (Fin M)) = (a ::ₘ (z : Multiset (Fin M))).erase d := by
          rw [← hN, Multiset.erase_cons_head]
        rw [hy2, B_one _ _ _ (by rw [← hN]; simp), Gc]
        ring
      · rw [if_neg hN, if_neg, zero_mul, mul_zero]
        intro h
        by_cases ha : a ∈ d ::ₘ (y : Multiset (Fin M))
        · apply hN; rw [← h, Multiset.cons_erase ha]
        · rw [Multiset.erase_of_notMem ha] at h
          have := congrArg Multiset.card h
          simp at this; omega
    · intro b _ hb; rw [if_neg hb, mul_zero]
    · simp

lemma gw_swp {M : ℕ} (y : Multiset (Fin M)) (a b : Fin M) (l : List (Fin M)) (h : a < b) :
    gw y (a :: b :: l) = q * gw y (b :: a :: l) := by
  simp only [gw, Multiset.cons_swap a b y, Multiset.countP_cons, Multiset.count_cons, h, h.not_gt,
    h.ne, h.ne', if_true, if_false, add_zero, pow_succ]
  ring

/-- Duality: a factor acts on the weight gw by a scalar. -/
lemma gw_yb {M : ℕ} (k i : ℕ) (r : K) (y : Multiset (Fin M)) (F : Multiset (Fin M) → List (Fin M) → K)
    (h : i + 1 < k) :
    sumW k (fun z => gw y z * yb i r (F z) z) = (q * r - 1) * sumW k (fun z => gw y z * F z z) := by
  induction i generalizing k y F with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [sumW_succ, sumW_succ]
    simp only [sumW_succ]
    set X : Fin M → Fin M → K := fun a b => sumW k (fun l => gw y (a :: b :: l) * F (a :: b :: l : List (Fin M)) (a :: b :: l)) with hX
    set Y : Fin M → Fin M → K := fun a b => sumW k (fun l => gw y (b :: a :: l) * F (a :: b :: l : List (Fin M)) (a :: b :: l)) with hY
    have hs : ∀ (a b : Fin M) (l : List (Fin M)), ((b :: a :: l : List (Fin M)) : Multiset (Fin M)) = (a :: b :: l : List (Fin M)) :=
      fun a b l => Multiset.coe_eq_coe.2 (List.Perm.swap a b l)
    have hXY : ∀ a b, a < b → X a b = q * Y a b := by
      intro a b h
      simp only [hX, hY, ← sumW_mul, gw_swp y a b _ h, mul_assoc]
    have hYX : ∀ a b, a < b → Y b a = q * X b a := by
      intro a b h
      simp only [hX, hY, ← sumW_mul, gw_swp y a b _ h, mul_assoc]
    have h1 : ∀ a b, sumW k (fun l => gw y (a :: b :: l) * yb 0 r (F (a :: b :: l : List (Fin M))) (a :: b :: l)) =
        if a = b then (q * r - 1) * X a b
        else if b < a then q * (r - 1) * Y b a + (q - 1) * X a b
        else (r - 1) * Y b a + (q - 1) * r * X a b := by
      intro a b
      have e1 : ∀ c : K, c * X a b = sumW k (fun l => c * (gw y (a :: b :: l) * F (a :: b :: l : List (Fin M)) (a :: b :: l))) :=
        fun c => (sumW_mul _ _ _).symm
      have e2 : ∀ c : K, c * Y b a = sumW k (fun l => c * (gw y (a :: b :: l) * F (b :: a :: l : List (Fin M)) (b :: a :: l))) :=
        fun c => (sumW_mul _ _ _).symm
      split_ifs with h1 h2
      · rw [e1]; apply sumW_congr; intro l _; simp only [yb, if_pos h1]; ring
      · rw [e1, e2, sumW, sumW, sumW, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [yb, if_neg h1, if_pos h2, hs a b]; ring
      · rw [e1, e2, sumW, sumW, sumW, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [yb, if_neg h1, if_neg h2, hs a b]; ring
    simp only [h1]
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    have hsw : ∀ f : Fin M → Fin M → K, ∑ a, ∑ b, f a b = ∑ a, ∑ b, f b a := fun f => Finset.sum_comm
    have h2 : ∀ f g : Fin M → Fin M → K, (∀ a b, f a b + f b a = g a b + g b a) →
        ∑ a, ∑ b, f a b = ∑ a, ∑ b, g a b := by
      intro f g hfg
      have e : ∑ a, ∑ b, f a b + ∑ a, ∑ b, f a b = ∑ a, ∑ b, g a b + ∑ a, ∑ b, g a b := by
        conv_lhs => rw [hsw f]; 
        conv_rhs => rw [hsw g]
        conv_lhs => lhs; rw [← hsw f]
        conv_rhs => lhs; rw [← hsw g]
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hfg a b
      have h2 : (2 : K) ≠ 0 := by
        have : Function.Injective (algebraMap (MvPolynomial ℕ ℚ) K) := IsFractionRing.injective _ _
        have h3 := this.ne (show (2 : MvPolynomial ℕ ℚ) ≠ 0 from two_ne_zero)
        simpa using h3
      have e' : (2 : K) * ∑ a, ∑ b, f a b = 2 * ∑ a, ∑ b, g a b := by rw [two_mul, two_mul, e]
      exact mul_left_cancel₀ h2 e'
    change _ = ∑ a, ∑ b, (q * r - 1) * X a b
    apply h2
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [if_neg h.ne, if_neg h.not_gt, if_neg h.ne', if_pos h, hXY a b h, hYX a b h]; ring
    · subst h; simp
    · rw [if_neg h.ne', if_pos h, if_neg h.ne, if_neg h.not_gt, hXY b a h, hYX b a h]; ring
  | succ i ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sumW_succ, sumW_succ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := ih k (a ::ₘ y) (fun m l => F (a ::ₘ m) (a :: l)) (by omega)
    simp only [gw, yb, mul_assoc, sumW_mul]
    simp only [Multiset.cons_coe] at this
    rw [this]; ring

lemma gw_run {M : ℕ} (w σ : List ℕ) (k : ℕ) (hk : σ.length = k) (hw : bd k w)
    (F : Multiset (Fin M) → List (Fin M) → K) :
    sumW k (fun z => gw 0 z * run u w σ (F z) z) = triv u w σ * sumW k (fun z => gw 0 z * F z z) := by
  induction w generalizing σ F with
  | nil => simp [run, triv]
  | cons i w ih =>
    simp only [run, triv]
    rw [ih (swp i σ) (by rw [swp_length, hk]) (fun j hj => hw j (by simp [hj]))
      (fun m => yb i (rat u i σ) (F m)), gw_yb k i _ 0 F (hw i (by simp))]
    ring

end run2

section run3
variable (u : ℕ → K)

/-! ### Exchange of two blocks -/

/-- The word that moves the k2 letters after a block of k1 letters to the left of it. -/
def bs (k1 : ℕ) : ℕ → List ℕ
  | 0 => []
  | k2 + 1 => dsc k1 ++ (bs k1 k2).map (· + 1)

lemma bs_fin (ps ts : List ℕ) : fin (bs ps.length ts.length) (ps ++ ts) = ts ++ ps := by
  induction ts with
  | nil => simp [bs, fin]
  | cons t ts ih =>
    have e : ps ++ t :: ts = (ps ++ [t]) ++ ts := by simp
    have h := fin_shift (bs ps.length ts.length) [t] (ps ++ ts) 1 rfl
    simp only [List.cons_append, List.nil_append] at h
    rw [List.length_cons, bs, fin_append, e, fin_suffix _ _ _ (by simpa using dsc_bd ps.length),
      dsc_fin, List.cons_append, h, ih, List.cons_append]

lemma bs_good (ps ts : List ℕ) (hlt : ∀ p ∈ ps, ∀ t ∈ ts, p < t) :
    good (bs ps.length ts.length) (ps ++ ts) := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    have e : ps ++ t :: ts = (ps ++ [t]) ++ ts := by simp
    have h := good_shift (bs ps.length ts.length) [t] (ps ++ ts) 1 rfl
      (ih fun p hp t ht => hlt p hp t (by simp [ht]))
    simp only [List.cons_append, List.nil_append] at h
    rw [List.length_cons, bs, good_append, e]
    refine ⟨good_suffix _ _ _ (dsc_good ps t fun p hp => hlt p hp t (by simp)), ?_⟩
    rw [fin_suffix _ _ _ (by simpa using dsc_bd ps.length), dsc_fin, List.cons_append]
    exact h

noncomputable def Psi {M : ℕ} (cb : K) (k1 : ℕ) :
    List ℕ → (Multiset (Fin M) → K) → List (Fin M) → List (Fin M) → Multiset (Fin M) → K
  | t :: ts, φ, x :: xs, d :: ds, r =>
      Psi cb k1 ts (fun y => Lp (u t / cb) k1 * (φ ((d ::ₘ y).erase x) * B (u t / cb / q ^ k1) y x d)) xs ds r
  | [], φ, _, _, r => φ r
  | _ :: _, φ, [], _, r => φ r
  | _ :: _, φ, _ :: _, [], r => φ r

lemma run_bs {M : ℕ} (cb : K) (hcb : cb ≠ 0) (ps : List ℕ) (hps : blk u cb ps) :
    ∀ (ts : List ℕ), (∀ t ∈ ts, q * (u t / cb) ≠ 1) → ∀ (φ : Multiset (Fin M) → K)
      (g v : List (Fin M) → K),
      (∀ y x : List (Fin M), y.length = ps.length → x.length = ts.length → v (y ++ x) = φ y * g x) →
      ∀ d r : List (Fin M), d.length = ts.length → r.length = ps.length →
        run u (bs ps.length ts.length) (ps ++ ts) v (d ++ r) =
          sumW ts.length (fun x => Psi u cb ps.length ts φ x d r * g x) := by
  intro ts
  induction ts with
  | nil =>
    intro _ φ g v hv d r hd hr
    have : d = [] := by simpa using hd
    subst this
    have := hv r [] hr rfl
    simp only [List.append_nil] at this
    simp [bs, run, sumW_zero, Psi, this]
  | cons t ts ih =>
    intro hx φ g v hv d r hd hr
    rcases d with _ | ⟨d, ds⟩
    · simp at hd
    have hds : ds.length = ts.length := by simpa using hd
    have e : ps ++ t :: ts = (ps ++ [t]) ++ ts := by simp
    have hbd : bd (ps ++ [t]).length (dsc ps.length) := by simpa using dsc_bd ps.length
    rw [List.length_cons, bs, run_append, e, fin_suffix _ _ _ hbd, dsc_fin, List.cons_append,
      List.cons_append, run_shift1]
    rw [run_congr u _ _ _ (fun l => ∑ x1, (1 : K) *
      ((fun y : Multiset (Fin M) => Lp (u t / cb) ps.length * (φ ((d ::ₘ y).erase x1) *
        B (u t / cb / q ^ ps.length) y x1 d)) (l.take ps.length : List (Fin M)) * g (x1 :: l.drop ps.length)))]
    · rw [run_sum, sumW_succ]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [one_mul, ih (fun t ht => hx t (by simp [ht])) (fun y : Multiset (Fin M) => Lp (u t / cb) ps.length * (φ ((d ::ₘ y).erase x1) *
        B (u t / cb / q ^ ps.length) y x1 d)) (fun x => g (x1 :: x)) _ ?_ ds r hds hr]
      · rfl
      · intro y x hy _
        simp [← hy]
    · intro l hl
      obtain ⟨y, x, rfl, hy⟩ : ∃ y x, l = y ++ x ∧ y.length = ps.length :=
        ⟨l.take ps.length, l.drop ps.length, (List.take_append_drop _ _).symm, by
          simp at hl ⊢; omega⟩
      have hxl : x.length = ts.length := by simp at hl; omega
      have h1 := run_suffix u (dsc ps.length) (ps ++ [t]) ts hbd v (d :: y) x (by simp [hy])
      rw [List.cons_append] at h1
      rw [h1, fused u cb hcb t (hx t (by simp)) ps hps φ (fun c => g (c :: x)) _ ?_ d y hy]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← hy]; simp only [List.take_left, List.drop_left]; ring
      · intro y c hy
        have := hv y (c :: x) hy (by simp [hxl])
        simpa using this

noncomputable def cw {M : ℕ} (cb : K) (k1 : ℕ) :
    Multiset (Fin M) → List ℕ → List (Fin M) → List (Fin M) → K
  | qs, t :: ts, x :: xs, d :: ds =>
      B (u t / cb / q ^ k1) (x ::ₘ (qs + (ds : Multiset (Fin M)))) x d * cw cb k1 (x ::ₘ qs) ts xs ds
  | _, [], _, _ => 1
  | _, _ :: _, [], _ => 1
  | _, _ :: _, _ :: _, [] => 1

noncomputable def LP (cb : K) (k1 : ℕ) (ts : List ℕ) : K := (ts.map fun t => Lp (u t / cb) k1).prod

lemma Psi_eval {M : ℕ} (cb : K) (k1 : ℕ) (ts : List ℕ) :
    ∀ (φ : Multiset (Fin M) → K) (qs : Multiset (Fin M)) (xs ds : List (Fin M)),
      xs.length = ts.length → ds.length = ts.length →
      Psi u cb k1 ts φ xs ds (qs + xs) = LP u cb k1 ts * cw u cb k1 qs ts xs ds * φ (qs + ds) := by
  induction ts with
  | nil =>
    intro φ qs xs ds hx hd
    rw [List.length_nil, List.length_eq_zero_iff] at hx hd; subst hx hd
    simp [Psi, LP, cw]
  | cons t ts ih =>
    intro φ qs xs ds hx hd
    rcases xs with _ | ⟨x, xs⟩
    · simp at hx
    rcases ds with _ | ⟨d, ds⟩
    · simp at hd
    have e1 : qs + ((x :: xs : List (Fin M)) : Multiset (Fin M)) = (x ::ₘ qs) + (xs : Multiset (Fin M)) := by
      rw [← Multiset.cons_coe, Multiset.add_cons, Multiset.cons_add]
    have e2 : qs + ((d :: ds : List (Fin M)) : Multiset (Fin M)) = d ::ₘ (qs + (ds : Multiset (Fin M))) := by
      rw [← Multiset.cons_coe, Multiset.add_cons]
    rw [e1, Psi, ih _ _ _ _ (by simpa using hx) (by simpa using hd), e2, Multiset.cons_add,
      Multiset.cons_swap, Multiset.erase_cons_head, cw]
    simp only [LP, List.map_cons, List.prod_cons]
    ring

/-! ### All rows -/

def Qw : ℕ → List ℕ → List ℕ
  | _, [] => []
  | k, k' :: ρ => (rv k' ++ Qw k' ρ).map (· + k) ++ (bs k' k').map (· + (k - k'))

def tp : ℕ → ℕ → List ℕ → List ℕ
  | s, k, [] => rr s k
  | s, k, k' :: ρ => (rr s k).take (k - k') ++ tp (s + k) k' ρ

def cv : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | s, k, k' :: ρ => (rr s k).drop (k - k') ++ cv (s + k) k' ρ

def Dec : ℕ → List ℕ → Prop
  | _, [] => True
  | k, k' :: ρ => k' ≤ k ∧ Dec k' ρ

lemma tp_length (ρ : List ℕ) : ∀ (s k : ℕ), Dec k ρ → (tp s k ρ).length = k := by
  induction ρ with
  | nil => intro s k _; simp [tp]
  | cons k' ρ ih => intro s k h; have := h.1; simp [tp, ih _ _ h.2]; omega

lemma mem_tp (ρ : List ℕ) : ∀ (s k x : ℕ), x ∈ tp s k ρ → s ≤ x ∧ x < s + k + ρ.sum := by
  induction ρ with
  | nil => intro s k x h; have := mem_rr.1 h; simp; omega
  | cons k' ρ ih =>
    intro s k x h
    simp only [tp, List.mem_append] at h
    rcases h with h | h
    · have := mem_rr.1 (List.mem_of_mem_take h); simp; omega
    · have := ih _ _ _ h; simp; omega

lemma range_split (s a b : ℕ) : List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
  rw [List.range'_append_1]

lemma Qw_fin_good (ρ : List ℕ) : ∀ (s k : ℕ), Dec k ρ →
    fin (Qw k ρ) (rr s k ++ List.range' (s + k) ρ.sum) = tp s k ρ ++ cv s k ρ ∧
      good (Qw k ρ) (rr s k ++ List.range' (s + k) ρ.sum) := by
  induction ρ with
  | nil => intro s k _; simp [Qw, fin, tp, cv, good]
  | cons k' ρ ih =>
    intro s k h
    obtain ⟨i1, i2⟩ := ih (s + k) k' h.2
    have hle := h.1
    have hrb : bd (List.range' (s + k) k').length (rv k') := by simpa using rv_bd k'
    have hg : good (rv k' ++ Qw k' ρ) (List.range' (s + k) (k' + ρ.sum)) := by
      rw [range_split, good_append]
      refine ⟨good_suffix _ _ _ (rv_good _ _), ?_⟩
      rw [fin_suffix _ _ _ hrb, rv_fin]; exact i2
    have hf : fin (rv k' ++ Qw k' ρ) (List.range' (s + k) (k' + ρ.sum)) = tp (s + k) k' ρ ++ cv (s + k) k' ρ := by
      rw [range_split, fin_append, fin_suffix _ _ _ hrb, rv_fin]; exact i1
    have h1 : fin ((rv k' ++ Qw k' ρ).map (· + k)) (rr s k ++ List.range' (s + k) (k' + ρ.sum)) =
        (rr s k).take (k - k') ++ (((rr s k).drop (k - k') ++ tp (s + k) k' ρ) ++ cv (s + k) k' ρ) := by
      rw [fin_shift _ _ _ k (by simp), hf]
      conv_lhs => rw [← List.take_append_drop (k - k') (rr s k)]
      simp only [List.append_assoc]
    have hdl : ((rr s k).drop (k - k')).length = k' := by simp; omega
    have htl := tp_length ρ (s + k) k' h.2
    have b1 := bs_fin ((rr s k).drop (k - k')) (tp (s + k) k' ρ)
    have b2 := bs_good ((rr s k).drop (k - k')) (tp (s + k) k' ρ) (fun p hp t ht => by
      have h1 := mem_rr.1 (List.mem_of_mem_drop hp); have h2 := mem_tp _ _ _ _ ht; omega)
    rw [hdl, htl] at b1 b2
    rw [List.sum_cons, Qw, fin_append, good_append, h1]
    refine ⟨?_, good_shift _ _ _ k (by simp) hg, good_shift _ _ _ (k - k') (by simp) (good_suffix _ _ _ b2)⟩
    rw [fin_shift _ _ _ (k - k') (by simp), fin_suffix _ _ _ (good_bd _ _ b2), b1]
    simp [tp, cv]

variable (c : ℕ → K)

/-- The parameters of the rows. -/
def RP : ℕ → ℕ → ℕ → List ℕ → Prop
  | i, s, k, [] => ∀ j < k, u (s + j) = q ^ j * c i
  | i, s, k, k' :: ρ => (∀ j < k, u (s + j) = q ^ j * c i) ∧ RP (i + 1) (s + k) k' ρ

lemma RP_row {i s k : ℕ} {ρ : List ℕ} (h : RP u c i s k ρ) : ∀ j < k, u (s + j) = q ^ j * c i := by
  cases ρ with
  | nil => exact h
  | cons k' ρ => exact h.1

lemma RP_mem (ρ : List ℕ) : ∀ (i s k x : ℕ), RP u c i s k ρ → s ≤ x → x < s + k + ρ.sum →
    ∃ i' j, i ≤ i' ∧ i' ≤ i + ρ.length ∧ u x = q ^ j * c i' := by
  induction ρ with
  | nil =>
    intro i s k x h h1 h2
    refine ⟨i, x - s, le_rfl, by simp, ?_⟩
    have := h (x - s) (by simp at h2; omega)
    rwa [Nat.add_sub_cancel' h1] at this
  | cons k' ρ ih =>
    intro i s k x h h1 h2
    by_cases hx : x < s + k
    · refine ⟨i, x - s, le_rfl, by omega, ?_⟩
      have := h.1 (x - s) (by omega)
      rwa [Nat.add_sub_cancel' h1] at this
    · obtain ⟨i', j, h3, h4, h5⟩ := ih (i + 1) (s + k) k' x h.2 (by omega) (by simp at h2; omega)
      exact ⟨i', j, by omega, by simp; omega, h5⟩

noncomputable def Cst : ℕ → ℕ → ℕ → List ℕ → K
  | _, _, _, [] => 1
  | i, s, k, k' :: ρ => triv u (rv k') (List.range' (s + k) k') * LP u (c i) k' (tp (s + k) k' ρ) *
      Cst (i + 1) (s + k) k' ρ

/-- The weighted sum over the fillings of the rows above a row with the reversed word z. -/
noncomputable def Asum {M : ℕ} : ℕ → ℕ → ℕ → List ℕ → List (Fin M) → (Multiset (Fin M) → K) → K
  | _, _, _, [], _, F => F 0
  | i, s, k, k' :: ρ, z, F => sumW k' (fun x =>
      cw u (c i) k' 0 (tp (s + k) k' ρ) x (z.drop (k - k')) *
        Asum (i + 1) (s + k) k' ρ x (fun m => F ((x : Multiset (Fin M)) + m)))

lemma Asum_mul {M : ℕ} (ρ : List ℕ) : ∀ (i s k : ℕ) (z : List (Fin M)) (a : K)
    (F : Multiset (Fin M) → K), Asum u c i s k ρ z (fun m => a * F m) = a * Asum u c i s k ρ z F := by
  induction ρ with
  | nil => intros; rfl
  | cons k' ρ ih =>
    intro i s k z a F
    simp only [Asum, ih, ← sumW_mul]
    exact sumW_congr fun l _ => by ring

lemma run_rv_sym {M : ℕ} (s k : ℕ) (τ : List ℕ) (Φ : Multiset (Fin M) → K) (G : List (Fin M) → K)
    (x r : List (Fin M)) (hx : x.length = k) :
    run u (rv k) (List.range' s k ++ τ) (fun l => Φ (l.take k : List (Fin M)) * G (l.drop k)) (x ++ r) =
      triv u (rv k) (List.range' s k) * (Φ x * G r) := by
  have hrb : bd (List.range' s k).length (rv k) := by simpa using rv_bd k
  rw [run_suffix u _ _ _ hrb _ _ _ (by simpa using hx),
    run_congr u _ _ _ (fun l : List (Fin M) => G r * Φ l) x, run_mul,
    run_sym u _ _ hrb Φ x (by simpa using hx)]
  · ring
  · intro l hl
    have : l.length = k := hl.trans hx
    subst this
    simp [mul_comm]

theorem rows_main {M : ℕ} (hc : ∀ i, c i ≠ 0) (H : ℕ)
    (hcc : ∀ i j, i < j → j < H → ∀ z : ℤ, q ^ z * (c j / c i) ≠ 1) (ρ : List ℕ) :
    ∀ (i s k : ℕ), Dec k ρ → RP u c i s k ρ → i + ρ.length < H →
      ∀ (Φ : Multiset (Fin M) → Multiset (Fin M) → K) (z : List (Fin M)), z.length = k →
      sumW ρ.sum (fun r => run u (Qw k ρ) (rr s k ++ List.range' (s + k) ρ.sum)
        (fun l => Φ (l.take k : List (Fin M)) r * if l.drop k = r then 1 else 0) (z ++ r)) =
        Cst u c i s k ρ * Asum u c i s k ρ z (Φ z) := by
  induction ρ with
  | nil =>
    intro i s k _ _ _ Φ z hz
    subst hz
    simp [sumW_zero, Qw, run, Cst, Asum]
  | cons k' ρ ih =>
    intro i s k hD hR hH Φ z hz
    have hle := hD.1
    obtain ⟨i1, i2⟩ := Qw_fin_good ρ (s + k) k' hD.2
    have hrb : bd (List.range' (s + k) k').length (rv k') := by simpa using rv_bd k'
    have hfr : fin (rv k') (List.range' (s + k) (k' + ρ.sum)) = rr (s + k) k' ++ List.range' (s + k + k') ρ.sum := by
      rw [range_split, fin_suffix _ _ _ hrb, rv_fin]
    have hf : fin (rv k' ++ Qw k' ρ) (List.range' (s + k) (k' + ρ.sum)) = tp (s + k) k' ρ ++ cv (s + k) k' ρ := by
      rw [fin_append, hfr]; exact i1
    have h1 : fin ((rv k' ++ Qw k' ρ).map (· + k)) (rr s k ++ List.range' (s + k) (k' + ρ.sum)) =
        (rr s k).take (k - k') ++ (((rr s k).drop (k - k') ++ tp (s + k) k' ρ) ++ cv (s + k) k' ρ) := by
      rw [fin_shift _ _ _ k (by simp), hf]
      conv_lhs => rw [← List.take_append_drop (k - k') (rr s k)]
      simp only [List.append_assoc]
    have hdl : ((rr s k).drop (k - k')).length = k' := by simp; omega
    have htl := tp_length ρ (s + k) k' hD.2
    have b2 := bs_good ((rr s k).drop (k - k')) (tp (s + k) k' ρ) (fun p hp t ht => by
      have h1 := mem_rr.1 (List.mem_of_mem_drop hp); have h2 := mem_tp _ _ _ _ ht; omega)
    rw [hdl, htl] at b2
    have hblk : blk u (c i) ((rr s k).drop (k - k')) := by
      have h0 := rr_blk u s k (c i) (RP_row u c hR)
      have : ∀ (n : ℕ) (l : List ℕ), blk u (c i) l → blk u (c i) (l.drop n) := by
        intro n
        induction n with
        | zero => intro l h; simpa using h
        | succ n ih => intro l h; rcases l with _ | ⟨a, l⟩
                       · simpa using h
                       · simpa using ih l h.2
      exact this _ _ h0
    have hts : ∀ t ∈ tp (s + k) k' ρ, q * (u t / c i) ≠ 1 := by
      intro t ht
      have h2 := mem_tp _ _ _ _ ht
      obtain ⟨i', j, h3, h4, h5⟩ := RP_mem u c ρ (i + 1) (s + k) k' t hR.2 h2.1 h2.2
      have := hcc i i' (by omega) (by simp at hH; omega) (1 + j)
      rw [zpow_add₀ q_ne_zero, zpow_one, zpow_natCast] at this
      rw [h5]; intro h6; apply this; rw [← h6]; ring
    set p := z.take (k - k') with hp
    set d := z.drop (k - k') with hd
    have hpl : p.length = k - k' := by simp [hp]; omega
    have hdl' : d.length = k' := by simp [hd]; omega
    have hzpd : z = p ++ d := (List.take_append_drop _ _).symm
    have hzm : (z : Multiset (Fin M)) = (p : Multiset (Fin M)) + d := by rw [Multiset.coe_add, ← hzpd]
    set g : List (Fin M) → List (Fin M) → List (Fin M) → K := fun r1 r2 x =>
      run u (rv k' ++ Qw k' ρ) (List.range' (s + k) (k' + ρ.sum))
        (fun l => if l = r1 ++ r2 then 1 else 0) (x ++ r2) with hg
    have hE : ∀ r1 r2 : List (Fin M), r1.length = k' → r2.length = ρ.sum →
        run u (Qw k (k' :: ρ)) (rr s k ++ List.range' (s + k) (k' + ρ.sum))
          (fun l => Φ (l.take k : List (Fin M)) (r1 ++ r2 : List (Fin M)) * if l.drop k = r1 ++ r2 then 1 else 0) (z ++ (r1 ++ r2)) =
        sumW k' (fun x => Psi u (c i) k' (tp (s + k) k' ρ)
          (fun y => Φ ((p : Multiset (Fin M)) + y) (r1 ++ r2 : List (Fin M))) x d r1 * g r1 r2 x) := by
      intro r1 r2 hr1 hr2
      rw [Qw, run_append, h1, hzpd, List.append_assoc p d, run_shift u _ _ _ _ _ _ _ (by simp) hpl,
        ← List.append_assoc d, run_suffix u _ _ _ (good_bd _ _ b2) _ _ _ (by simp [hdl', hr1, htl]; omega)]
      have := run_bs u (c i) (hc i) _ hblk (tp (s + k) k' ρ) hts
        (fun y : Multiset (Fin M) => Φ ((p : Multiset (Fin M)) + y) (r1 ++ r2 : List (Fin M))) (g r1 r2)
      rw [hdl, htl] at this
      refine this _ ?_ d r1 hdl' hr1
      intro y x hy hx
      have e : p ++ ((y ++ x) ++ r2) = (p ++ y) ++ (x ++ r2) := by simp
      rw [e, run_shift u _ _ _ _ _ _ _ (by simp) (by simp [hpl, hy]; omega), hg, ← run_mul]
      apply run_congr
      intro l _
      have hpy : (p ++ y).length = k := by simp [hpl, hy]; omega
      have t1 : ((p ++ y) ++ l).take k = p ++ y := by rw [← hpy]; exact List.take_left
      have t2 : ((p ++ y) ++ l).drop k = l := by rw [← hpy]; exact List.drop_left
      rw [t1, t2, Multiset.coe_add]
    rw [List.sum_cons, sumW_add]
    rw [sumW_congr (fun r1 hr1 => sumW_congr (fun r2 hr2 => hE r1 r2 hr1 hr2))]
    have hsw : ∀ f : List (Fin M) → List (Fin M) → List (Fin M) → K,
        sumW k' (fun r1 => sumW ρ.sum (fun r2 => sumW k' (fun x => f r1 r2 x))) =
        sumW k' (fun x => sumW ρ.sum (fun r2 => sumW k' (fun r1 => f r1 r2 x))) := by
      intro f
      rw [sumW_congr (fun r1 _ => sumW_comm ρ.sum k' (fun r2 x => f r1 r2 x)), sumW_comm k' k']
      exact sumW_congr fun x _ => sumW_comm _ _ _
    rw [hsw, Cst, Asum, ← sumW_mul]
    apply sumW_congr
    intro x hx
    set Φ2 : Multiset (Fin M) → Multiset (Fin M) → K := fun m m2 =>
      Psi u (c i) k' (tp (s + k) k' ρ) (fun y => Φ ((p : Multiset (Fin M)) + y) (m + m2)) x d m with hΦ2
    have hI := ih (i + 1) (s + k) k' hD.2 hR.2 (by simp at hH; omega) Φ2 x hx
    have hE2 : ∀ r2 : List (Fin M), r2.length = ρ.sum →
        sumW k' (fun r1 => Psi u (c i) k' (tp (s + k) k' ρ)
          (fun y => Φ ((p : Multiset (Fin M)) + y) (r1 ++ r2 : List (Fin M))) x d r1 * g r1 r2 x) =
        triv u (rv k') (List.range' (s + k) k') *
          run u (Qw k' ρ) (rr (s + k) k' ++ List.range' (s + k + k') ρ.sum)
            (fun l => Φ2 (l.take k' : List (Fin M)) r2 * if l.drop k' = r2 then 1 else 0) (x ++ r2) := by
      intro r2 hr2
      rw [hg, ← run_sumW, run_append, hfr, ← run_mul]
      apply run_congr
      intro l hl
      have hl' : l.length = k' + ρ.sum := by rw [hl]; simp [hx, hr2]
      have hl2 : (l.take k').length = k' := by simp [hl']
      rw [← run_rv_sym u (s + k) k' (List.range' (s + k + k') ρ.sum) (fun m => Φ2 m r2)
        (fun l => if l = r2 then 1 else 0) (l.take k') (l.drop k') hl2, List.take_append_drop, ← range_split]
      apply run_congr
      intro l3 hl3
      have hl3' : (l3.take k').length = k' := by simp [hl3, hl']
      by_cases hd3 : l3.drop k' = r2
      · have e3 : l3 = l3.take k' ++ r2 := by rw [← hd3]; exact (List.take_append_drop _ _).symm
        rw [if_pos hd3, mul_one]
        have : ∀ r1 : List (Fin M), (if l3 = r1 ++ r2 then (1 : K) else 0) = if l3.take k' = r1 then 1 else 0 := by
          intro r1
          congr 1
          apply propext
          constructor
          · intro h; rw [e3] at h; exact List.append_cancel_right h
          · intro h; rw [← h]; exact e3
        simp only [this]
        rw [sumW_single k' _ _ hl3', hΦ2]
        simp only [Multiset.coe_add]
      · rw [if_neg hd3, mul_zero]
        refine (sumW_congr (g := fun _ => (0 : K)) ?_).trans (by simp [sumW])
        intro r1 hr1
        rw [if_neg, mul_zero]
        intro h; apply hd3; rw [h, ← hr1]; exact List.drop_left
    rw [sumW_congr hE2, sumW_mul, hI]
    have hev : Φ2 x = fun m2 => (LP u (c i) k' (tp (s + k) k' ρ) * cw u (c i) k' 0 (tp (s + k) k' ρ) x d) *
        Φ z ((x : Multiset (Fin M)) + m2) := by
      funext m2
      have := Psi_eval u (c i) k' (tp (s + k) k' ρ) (fun y => Φ ((p : Multiset (Fin M)) + y) (x + m2)) 0 x d
        (by rw [htl, hx]) (by rw [htl, hdl'])
      rw [zero_add, zero_add] at this
      rw [hΦ2, hzm]; exact this
    rw [hev, Asum_mul]
    ring

lemma Cst_ne_zero (hc : ∀ i, c i ≠ 0) (H : ℕ)
    (hcc : ∀ i j, i < j → j < H → ∀ z : ℤ, q ^ z * (c j / c i) ≠ 1) (ρ : List ℕ) :
    ∀ (i s k : ℕ), Dec k ρ → RP u c i s k ρ → i + ρ.length < H → Cst u c i s k ρ ≠ 0 := by
  induction ρ with
  | nil => intros; simp [Cst]
  | cons k' ρ ih =>
    intro i s k hD hR hH
    rw [Cst]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (ih _ _ _ hD.2 hR.2 (by simp at hH; omega))
    · apply triv_ne_zero u _ _ (rv_good _ _)
      intro a ha b hb hab
      rw [List.mem_range'_1] at ha hb
      have h1 := RP_row u c hR.2 (a - (s + k)) (by omega)
      have h2 := RP_row u c hR.2 (b - (s + k)) (by omega)
      rw [Nat.add_sub_cancel' ha.1] at h1
      rw [Nat.add_sub_cancel' hb.1] at h2
      have h3 : q * (u b / u a) = q ^ (b - a + 1) := by
        have hq := pow_ne_zero (a - (s + k)) q_ne_zero
        rw [h1, h2, show b - (s + k) = (b - a) + (a - (s + k)) by omega, pow_add, pow_succ']
        have := hc (i + 1)
        field_simp
      rw [h3]; exact q_pow_ne_one (Nat.succ_pos _)
    · unfold LP
      rw [Ne, List.prod_eq_zero_iff, List.mem_map]
      rintro ⟨t, ht, h0⟩
      have h2 := mem_tp _ _ _ _ ht
      obtain ⟨i', j, h3, h4, h5⟩ := RP_mem u c ρ (i + 1) (s + k) k' t hR.2 h2.1 h2.2
      refine Lp_ne_zero _ _ (fun z => ?_) h0
      have := hcc i i' (by omega) (by simp at hH; omega) (z + j)
      rw [zpow_add₀ q_ne_zero, zpow_natCast] at this
      rw [h5]; intro h6; apply this; rw [← h6]; ring

open Classical in
theorem trace_top {M : ℕ} (hc : ∀ i, c i ≠ 0) (H : ℕ)
    (hcc : ∀ i j, i < j → j < H → ∀ z : ℤ, q ^ z * (c j / c i) ≠ 1) (k : ℕ) (ρ : List ℕ)
    (hD : Dec k ρ) (hR : RP u c 0 0 k ρ) (hH : ρ.length < H) (TA : List ℕ) (hTA : good TA (tp 0 k ρ))
    (φ : Multiset (Fin M) → K) :
    sumW (k + ρ.sum) (fun w : List (Fin M) => run u (rv k ++ Qw k ρ ++ TA) (List.range' 0 (k + ρ.sum))
        (fun l => if l = w then 1 else 0) w * φ w) =
      (Gc k * triv u TA (tp 0 k ρ) * Cst u c 0 0 k ρ) *
        sumW k (fun z => gw 0 z * Asum u c 0 0 k ρ z (fun m => φ ((z : Multiset (Fin M)) + m))) := by
  obtain ⟨i1, i2⟩ := Qw_fin_good ρ 0 k hD
  have hrb : bd (List.range' 0 k).length (rv k) := by simpa using rv_bd k
  have htl := tp_length ρ 0 k hD
  have hfr : fin (rv k) (List.range' 0 (k + ρ.sum)) = rr 0 k ++ List.range' (0 + k) ρ.sum := by
    rw [range_split, fin_suffix _ _ _ hrb, rv_fin]
  set st := rr 0 k ++ List.range' (0 + k) ρ.sum with hst
  set W : Multiset (Fin M) → List (Fin M) → List (Fin M) → K := fun m r a =>
    φ (m + r) * run u (Qw k ρ) st (fun l => (if ((l.take k : List (Fin M)) : Multiset (Fin M)) = m then 1 else 0) *
      if l.drop k = r then 1 else 0) (a ++ r) with hW
  have hterm : ∀ z r : List (Fin M), z.length = k → r.length = ρ.sum →
      run u (rv k ++ Qw k ρ ++ TA) (List.range' 0 (k + ρ.sum))
        (fun l => if l = z ++ r then 1 else 0) (z ++ r) * φ ((z ++ r : List (Fin M)) : Multiset (Fin M)) =
      Gc k * (gw 0 z * run u TA (tp 0 k ρ) (W z r) z) := by
    intro z r hz hr
    rw [run_append, run_append, fin_append, hfr, i1,
      run_suffix u _ _ _ (good_bd _ _ hTA) _ _ _ (by rw [htl, hz])]
    rw [mul_comm, ← mul_assoc, ← run_mul, ← run_mul]
    apply run_congr
    intro a ha
    rw [hW]
    simp only []
    rw [← mul_assoc, ← run_mul, ← run_mul]
    apply run_congr
    intro l hl
    have hl2 : (l.take k).length = k := by rw [List.length_take, hl, List.length_append]; omega
    have h0 := run_suffix u (rv k) (List.range' 0 k) (List.range' (0 + k) ρ.sum) hrb
      (fun l => if l = z ++ r then (1 : K) else 0) (l.take k) (l.drop k) (by simpa using hl2)
    rw [List.take_append_drop, ← range_split] at h0
    rw [h0]
    have hll : (l.drop k).length = r.length := by rw [List.length_drop, hl, List.length_append, ha, hz]; omega
    have h3 : (fun l' : List (Fin M) => if l' ++ l.drop k = z ++ r then (1 : K) else 0) =
        fun l' => (if l.drop k = r then 1 else 0) * (if l' = z then 1 else 0) := by
      funext l'
      have : l' ++ l.drop k = z ++ r ↔ l' = z ∧ l.drop k = r := by
        constructor
        · intro h; exact List.append_inj' h hll
        · rintro ⟨h1, h2⟩; rw [h1, h2]
      by_cases h1 : l' = z <;> by_cases h2 : l.drop k = r <;> simp [this, h1, h2]
    rw [h3, run_mul, run_rv u 0 (c 0) (hc 0) k (RP_row u c hR) z _ hz hl2, ← Multiset.coe_add]
    split_ifs <;> ring
  rw [sumW_add, sumW_congr (fun z hz => sumW_congr (fun r hr => hterm z r hz hr))]
  simp only [sumW_mul]
  rw [show sumW k (fun z => gw 0 z * sumW ρ.sum (fun r => run u TA (tp 0 k ρ) (W z r) z)) =
    sumW ρ.sum (fun r => sumW k (fun z => gw 0 z * run u TA (tp 0 k ρ) (W z r) z)) by
      simp only [← sumW_mul]; exact sumW_comm _ _ _]
  have hg := fun r => gw_run u TA (tp 0 k ρ) k htl (by have := good_bd _ _ hTA; rwa [htl] at this)
    (fun m => W m r)
  simp only [hg]
  rw [sumW_mul, sumW_comm]
  simp only [sumW_mul]
  rw [mul_assoc, mul_assoc, ← sumW_mul k (Cst u c 0 0 k ρ)]
  congr 2
  apply sumW_congr
  intro z hz
  have := rows_main u c hc H hcc ρ 0 0 k hD hR (by omega)
    (fun m r => φ ((z : Multiset (Fin M)) + r) * if m = (z : Multiset (Fin M)) then 1 else 0) z hz
  simp only [if_true, mul_one] at this
  rw [mul_left_comm, ← this]
  congr 1
  apply sumW_congr
  intro r _
  rw [hW]
  simp only []
  rw [← run_mul]
  apply run_congr
  intro l _
  ring

end run3

section words

/-! ### Sorting words, inversions, and the link with the matrices -/

lemma exists_insert (l : List ℕ) (x : ℕ) (hl : l.Pairwise (· > ·)) (hx : x ∉ l) :
    ∃ w, good w (x :: l) ∧ (fin w (x :: l)).Pairwise (· > ·) := by
  induction l with
  | nil => exact ⟨[], trivial, by simp [fin]⟩
  | cons b l ih =>
    rw [List.pairwise_cons] at hl
    have hxb : x ≠ b := fun h => hx (by simp [h])
    by_cases h : x < b
    · obtain ⟨w, h1, h2⟩ := ih hl.2 (fun h => hx (by simp [h]))
      have hs := fin_shift w [b] (x :: l) 1 rfl
      have hg := good_shift w [b] (x :: l) 1 rfl h1
      simp only [List.cons_append, List.nil_append] at hs hg
      refine ⟨0 :: w.map (· + 1), ⟨⟨by simp, by simpa using h⟩, hg⟩, ?_⟩
      simp only [fin, swp]
      rw [hs, List.pairwise_cons]
      refine ⟨fun a ha => ?_, h2⟩
      rcases List.mem_cons.1 ((fin_perm w _).mem_iff.1 ha) with rfl | ha
      · exact h
      · exact hl.1 a ha
    · refine ⟨[], trivial, ?_⟩
      simp only [fin]
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun a ha => ?_, hl⟩
      have hbx : b < x := by omega
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hbx
      · exact lt_trans (hl.1 a ha) hbx

lemma exists_sort (σ : List ℕ) (h : σ.Nodup) :
    ∃ w, good w σ ∧ (fin w σ).Pairwise (· > ·) := by
  induction σ with
  | nil => exact ⟨[], trivial, by simp [fin]⟩
  | cons x σ ih =>
    rw [List.nodup_cons] at h
    obtain ⟨w, h1, h2⟩ := ih h.2
    obtain ⟨w', h3, h4⟩ := exists_insert (fin w σ) x h2 (fun hx => h.1 ((fin_perm w σ).mem_iff.1 hx))
    have hs := fin_shift w [x] σ 1 rfl
    have hg := good_shift w [x] σ 1 rfl h1
    simp only [List.cons_append, List.nil_append] at hs hg
    refine ⟨w.map (· + 1) ++ w', ?_, ?_⟩
    · rw [good_append, hs]; exact ⟨hg, h3⟩
    · rw [fin_append, hs]; exact h4

def inv : List ℕ → ℕ
  | [] => 0
  | a :: l => l.countP (· < a) + inv l

lemma inv_swp (i : ℕ) (σ : List ℕ) (h1 : i + 1 < σ.length) (h2 : σ.getD i 0 < σ.getD (i + 1) 0) :
    inv (swp i σ) = inv σ + 1 := by
  induction i generalizing σ with
  | zero =>
    rcases σ with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h1
    · simp at h1
    · have h : a < b := by simpa using h2
      simp only [swp, inv, List.countP_cons]
      simp [h, h.not_gt]
      omega
  | succ i ih =>
    rcases σ with _ | ⟨a, l⟩
    · simp at h1
    · simp only [swp, inv]
      rw [ih l (by simpa using h1) (by simpa using h2), (swp_perm i l).countP_eq]
      omega

lemma inv_fin (w σ : List ℕ) (h : good w σ) : inv (fin w σ) = inv σ + w.length := by
  induction w generalizing σ with
  | nil => simp [fin]
  | cons i w ih =>
    simp only [fin, List.length_cons]
    rw [ih _ h.2, inv_swp i σ h.1.1 h.1.2]; omega

lemma inv_range (k s : ℕ) : inv (List.range' s k) = 0 := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, inv, ih, add_zero, List.countP_eq_zero]
    intro a ha
    have := (List.mem_range'_1.1 ha).1
    simp; omega

lemma countP_sum (l : List ℕ) (a : ℕ) :
    l.countP (· < a) = ∑ j ∈ Finset.range l.length, if l.getD j 0 < a then 1 else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.countP_cons, ih]
    simp

lemma inv_card (L : List ℕ) :
    ((Finset.range L.length ×ˢ Finset.range L.length).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ L.getD p.2 0 < L.getD p.1 0)).card = inv L := by
  rw [Finset.card_filter, Finset.sum_product]
  induction L with
  | nil => simp [inv]
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', inv, ← ih, countP_sum, add_comm]
    congr 1
    · rw [Finset.sum_range_succ']
      simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ']
      simp

lemma swp_getElem? {α : Type} (i : ℕ) (l : List α) (h : i + 1 < l.length) (j : ℕ) :
    (swp i l)[j]? = l[(Equiv.swap i (i + 1)) j]? := by
  induction i generalizing l j with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp at h
    · rcases j with _ | _ | j
      · simp [swp]
      · simp [swp]
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; simp [swp]
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at h
    · rcases j with _ | j
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]; simp [swp]
      · have : (Equiv.swap (i + 1) (i + 1 + 1)) (j + 1) = (Equiv.swap i (i + 1)) j + 1 := by
          simp only [Equiv.swap_apply_def]; split_ifs <;> omega
        rw [this]; simpa [swp] using ih l (by simpa using h) j

lemma swp_getD (i : ℕ) (l : List ℕ) (h : i + 1 < l.length) (j : ℕ) :
    (swp i l).getD j 0 = l.getD ((Equiv.swap i (i + 1)) j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, swp_getElem? i l h]

lemma endpoint_fin (w : List ℕ) : ∀ (σ : List ℕ) (f : ℕ → ℕ), bd σ.length w →
    (∀ i < σ.length, σ.getD i 0 = f i) → ∀ i < σ.length, endpoint w f i = (fin w σ).getD i 0 := by
  induction w with
  | nil => intro σ f _ h i hi; exact (h i hi).symm
  | cons i w ih =>
    intro σ f hw h j hj
    have hi := hw i (by simp)
    simp only [endpoint, fin]
    refine ih (swp i σ) _ (by rw [swp_length]; exact fun j hj => hw j (by simp [hj])) ?_ j (by rwa [swp_length])
    intro j hj
    rw [swp_length] at hj
    rw [swp_getD i σ hi, h _ (by rw [Equiv.swap_apply_def]; split_ifs <;> omega)]
    rfl

lemma yb_formula {M : ℕ} (i : ℕ) (r : K) (v : List (Fin M) → K) (l : List (Fin M)) (h : i + 1 < l.length) :
    yb i r v l = if l[i] = l[i + 1] then (q * r - 1) * v l
      else if l[i + 1] < l[i] then q * (r - 1) * v (swp i l) + (q - 1) * v l
      else (r - 1) * v (swp i l) + (q - 1) * r * v l := by
  induction i generalizing l v with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at h
    · simp at h
    · simp [yb, swp]
  | succ i ih =>
    rcases l with _ | ⟨a, l⟩
    · simp at h
    · simp only [yb, swp]
      rw [ih _ l (by simpa using h)]
      simp

/-- The matrices of the reduction. -/
noncomputable def TT (n M : ℕ) (i : ℕ) : Matrix (Fin n → Fin M) (Fin n → Fin M) K :=
  if hi : i + 1 < n then Matrix.of fun w1 w2 =>
            let a := w1 ⟨i, by omega⟩; let b := w1 ⟨i + 1, hi⟩
            let sw : Fin n → Fin M := w1 ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩
            if a = b then (if w2 = w1 then q else 0)
            else if b < a then (if w2 = sw then 1 else 0)
            else (if w2 = sw then q else 0) + (if w2 = w1 then q - 1 else 0)
          else 0

lemma swp_ofFn {n M : ℕ} (i : ℕ) (hi : i + 1 < n) (y : Fin n → Fin M) :
    swp i (List.ofFn y) = List.ofFn (y ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) := by
  apply List.ext_getElem?
  intro j
  rw [swp_getElem? i _ (by simpa using hi)]
  by_cases hj : j < n
  · have h1 : (Equiv.swap i (i + 1)) j < n := by rw [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos h1, dif_pos hj]
    simp only [Function.comp_apply]
    congr 2
    apply Fin.ext
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> rfl
  · have h1 : ¬ (Equiv.swap i (i + 1)) j < n := by rw [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_neg h1, dif_neg hj]

lemma step_link {n M : ℕ} (i : ℕ) (hi : i + 1 < n) (r : K) (v : List (Fin M) → K) (y : Fin n → Fin M) :
    ∑ x, v (List.ofFn x) * ((r - 1) • TT n M i + (q - 1) • (1 : Matrix (Fin n → Fin M) (Fin n → Fin M) K)) x y =
      yb i r v (List.ofFn y) := by
  set e : Equiv.Perm (Fin n) := Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ with he
  have hee : ∀ x : Fin n → Fin M, (x ∘ e) ∘ e = x := by
    intro x; funext j; simp [he]
  have hsw : ∀ x : Fin n → Fin M, y = x ∘ e ↔ x = y ∘ e := by
    intro x; constructor
    · rintro rfl; exact (hee x).symm
    · rintro rfl; exact (hee y).symm
  have e1 : ∀ x : Fin n → Fin M, (x ∘ e) ⟨i, by omega⟩ = x ⟨i + 1, hi⟩ := by intro x; simp [he]
  have e2 : ∀ x : Fin n → Fin M, (x ∘ e) ⟨i + 1, hi⟩ = x ⟨i, by omega⟩ := by intro x; simp [he]
  have hT : ∀ x, TT n M i x y = (if x = y then (if y ⟨i, by omega⟩ = y ⟨i + 1, hi⟩ then q else if y ⟨i + 1, hi⟩ < y ⟨i, by omega⟩ then 0 else q - 1) else 0) +
      (if x = y ∘ e then (if y ⟨i, by omega⟩ = y ⟨i + 1, hi⟩ then 0 else if y ⟨i + 1, hi⟩ < y ⟨i, by omega⟩ then q else 1) else 0) := by
    intro x
    simp only [TT, dif_pos hi, Matrix.of_apply]
    rw [← he]
    simp only [hsw x, eq_comm (a := y) (b := x)]
    by_cases h1 : x = y
    · subst h1
      have h3 : x = x ∘ e ↔ x ⟨i, by omega⟩ = x ⟨i + 1, hi⟩ := by
        constructor
        · intro h; conv_lhs => rw [h]
          exact e1 x
        · intro h; funext j
          simp only [Function.comp_apply, he, Equiv.swap_apply_def]
          split_ifs with h4 h5
          · rw [h4, h]
          · rw [h5, h]
          · rfl
      simp only [h3]
      split_ifs <;> simp
    · by_cases h2 : x = y ∘ e
      · subst h2
        rw [e1, e2]
        simp only [if_neg h1, if_true]
        rcases lt_trichotomy (y ⟨i, by omega⟩) (y ⟨i + 1, hi⟩) with h | h | h
        · simp [h.ne, h.ne', h, h.not_gt]
        · simp [h]
        · simp [h.ne, h.ne', h, h.not_gt]
      · simp [h1, h2]
  have h1 : ∀ x, v (List.ofFn x) * ((r - 1) • TT n M i + (q - 1) • (1 : Matrix (Fin n → Fin M) (Fin n → Fin M) K)) x y =
      (if x = y then v (List.ofFn x) * ((r - 1) * (if y ⟨i, by omega⟩ = y ⟨i + 1, hi⟩ then q else if y ⟨i + 1, hi⟩ < y ⟨i, by omega⟩ then 0 else q - 1) + (q - 1)) else 0) +
      (if x = y ∘ e then v (List.ofFn x) * ((r - 1) * (if y ⟨i, by omega⟩ = y ⟨i + 1, hi⟩ then 0 else if y ⟨i + 1, hi⟩ < y ⟨i, by omega⟩ then q else 1)) else 0) := by
    intro x
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hT, Matrix.one_apply, smul_eq_mul, smul_eq_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), yb_formula i r v _ (by simpa using hi), swp_ofFn i hi]
  simp only [List.getElem_ofFn, ← he]
  split_ifs <;> ring

lemma link {n M : ℕ} (u : ℕ → K) (w : List ℕ) : ∀ (σ : List ℕ) (f : ℕ → ℕ), σ.length = n → bd n w →
    (∀ i < n, σ.getD i 0 = f i) → ∀ (v : List (Fin M) → K) (y : Fin n → Fin M),
    ∑ x, v (List.ofFn x) * (yangBaxter (A := Matrix (Fin n → Fin M) (Fin n → Fin M) K) (TT n M) u w f) x y =
      run u w σ v (List.ofFn y) := by
  induction w with
  | nil =>
    intro σ f _ _ _ v y
    simp [yangBaxter, run, Matrix.one_apply]
  | cons i w ih =>
    intro σ f hσ hw h v y
    have hi := hw i (by simp)
    simp only [yangBaxter, run]
    rw [← ih (swp i σ) (f ∘ Equiv.swap i (i + 1)) (by rw [swp_length, hσ]) (fun j hj => hw j (by simp [hj])) ?_]
    · simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← step_link i hi, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [rat, h i (by omega), h (i + 1) hi, mul_assoc]
    · intro j hj
      rw [swp_getD i σ (by omega), h _ (by rw [Equiv.swap_apply_def]; split_ifs <;> omega)]
      rfl

end words

section shape

/-! ### The rows of a Young diagram -/

def rl {α : Type} (f : ℕ → α) (k : ℕ) : List α := ((List.range k).map f).reverse

@[simp] lemma rl_length {α : Type} (f : ℕ → α) (k : ℕ) : (rl f k).length = k := by simp [rl]

lemma rl_succ {α : Type} (f : ℕ → α) (k : ℕ) : rl f (k + 1) = f k :: rl f k := by
  simp [rl, List.range_succ]

lemma rl_split {α : Type} (f : ℕ → α) (b a : ℕ) :
    rl f (b + a) = rl (fun j => f (b + j)) a ++ rl f b := by
  induction a with
  | zero => simp [rl]
  | succ a ih => rw [← add_assoc, rl_succ, ih, rl_succ, List.cons_append]

lemma rl_congr {α : Type} {f g : ℕ → α} {k : ℕ} (h : ∀ j < k, f j = g j) : rl f k = rl g k := by
  unfold rl
  congr 1
  exact List.map_congr_left fun j hj => h j (List.mem_range.1 hj)

lemma mem_rl {α : Type} {f : ℕ → α} {k : ℕ} {x : α} : x ∈ rl f k ↔ ∃ j < k, f j = x := by
  simp [rl]

lemma rl_coe {α : Type} (f : ℕ → α) (k : ℕ) :
    (rl f k : Multiset α) = (Finset.range k).val.map f := by
  rw [rl, Multiset.coe_reverse]; rfl

lemma rr_eq (s k : ℕ) : rr s k = rl (fun j => s + j) k := by
  rw [rr, rl, List.range'_eq_map_range]

lemma rl_take {α : Type} (f : ℕ → α) {k k' : ℕ} (h : k' ≤ k) :
    (rl f k).take (k - k') = rl (fun j => f (k' + j)) (k - k') := by
  have e : rl f k = rl (fun j => f (k' + j)) (k - k') ++ rl f k' := by
    rw [← rl_split, Nat.add_sub_cancel' h]
  rw [e, List.take_left' (by simp)]

lemma rl_drop {α : Type} (f : ℕ → α) {k k' : ℕ} (h : k' ≤ k) :
    (rl f k).drop (k - k') = rl f k' := by
  have e : rl f k = rl (fun j => f (k' + j)) (k - k') ++ rl f k' := by
    rw [← rl_split, Nat.add_sub_cancel' h]
  rw [e, List.drop_left' (by simp)]

variable (μ : YoungDiagram)

def SS (i : ℕ) : ℕ := ∑ k ∈ Finset.range i, μ.rowLen k

lemma SS_succ (i : ℕ) : SS μ (i + 1) = SS μ i + μ.rowLen i := Finset.sum_range_succ _ _

lemma SS_mono {i j : ℕ} (h : i ≤ j) : SS μ i ≤ SS μ j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The rows above the row i. -/
def rows (i m : ℕ) : List ℕ := (List.range' (i + 1) m).map μ.rowLen

lemma rows_succ (i m : ℕ) : rows μ i (m + 1) = μ.rowLen (i + 1) :: rows μ (i + 1) m := by
  simp [rows, List.range'_succ]

lemma rows_sum (m : ℕ) : ∀ i, SS μ i + (μ.rowLen i + (rows μ i m).sum) = SS μ (i + m + 1) := by
  induction m with
  | zero => intro i; simp [rows, SS_succ]
  | succ m ih =>
    intro i
    have := ih (i + 1)
    rw [rows_succ, List.sum_cons, show i + (m + 1) + 1 = i + 1 + m + 1 by omega, ← this, SS_succ]; omega

lemma rows_Dec (m : ℕ) : ∀ i, Dec (μ.rowLen i) (rows μ i m) := by
  induction m with
  | zero => intro i; trivial
  | succ m ih => intro i; rw [rows_succ]; exact ⟨μ.rowLen_anti _ _ (Nat.le_succ i), ih _⟩

/-- The label of the top cell of the column j. -/
def tau (j : ℕ) : ℕ := SS μ (μ.colLen j - 1) + j

def up (i : ℕ) : List ℕ := rl (fun j => SS μ i + (μ.rowLen (i + 1) + j)) (μ.rowLen i - μ.rowLen (i + 1))
def dn (i : ℕ) : List ℕ := rl (fun j => SS μ i + j) (μ.rowLen (i + 1))

lemma colLen_eq {i j : ℕ} (h1 : j < μ.rowLen i) (h2 : ¬ j < μ.rowLen (i + 1)) : μ.colLen j = i + 1 := by
  have h3 := YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h1)
  have h4 : ¬ i + 1 < μ.colLen j := fun h =>
    h2 (YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 h))
  omega

lemma tp_rows (m : ℕ) : ∀ i, μ.rowLen (i + m + 1) = 0 →
    tp (SS μ i) (μ.rowLen i) (rows μ i m) = rl (tau μ) (μ.rowLen i) := by
  induction m with
  | zero =>
    intro i h
    simp only [rows, List.range'_zero, List.map_nil, tp, rr_eq]
    apply rl_congr
    intro j hj
    rw [tau, colLen_eq μ hj (by simp at h; omega)]; rfl
  | succ m ih =>
    intro i h
    have hle := μ.rowLen_anti _ _ (Nat.le_succ i)
    rw [rows_succ, tp, ← SS_succ, ih (i + 1) (by rw [← h]; congr 1; omega), rr_eq, rl_take _ hle]
    conv_rhs => rw [← Nat.add_sub_cancel' hle, rl_split]
    congr 1
    apply rl_congr
    intro j hj
    rw [tau, colLen_eq μ (i := i) (by simp at hj ⊢; omega) (by simp)]; rfl

lemma tp_up (m : ℕ) : ∀ i, μ.rowLen (i + m + 1) = 0 →
    tp (SS μ i) (μ.rowLen i) (rows μ i m) = (List.range' i (m + 1)).flatMap (up μ) := by
  induction m with
  | zero =>
    intro i h
    simp at h
    simp [rows, tp, rr_eq, up, h]
  | succ m ih =>
    intro i h
    have hle := μ.rowLen_anti _ _ (Nat.le_succ i)
    rw [rows_succ, tp, ← SS_succ, ih (i + 1) (by rw [← h]; congr 1; omega), rr_eq, rl_take _ hle,
      List.range'_succ (s := i), List.flatMap_cons]
    rfl

lemma cv_dn (m : ℕ) : ∀ i, μ.rowLen (i + m + 1) = 0 →
    cv (SS μ i) (μ.rowLen i) (rows μ i m) = (List.range' i (m + 1)).flatMap (dn μ) := by
  induction m with
  | zero =>
    intro i h
    simp at h
    simp [rows, cv, dn, h, rl]
  | succ m ih =>
    intro i h
    have hle := μ.rowLen_anti _ _ (Nat.le_succ i)
    rw [rows_succ, cv, ← SS_succ, ih (i + 1) (by rw [← h]; congr 1; omega), rr_eq, rl_drop _ hle,
      List.range'_succ (s := i), List.flatMap_cons]
    rfl

lemma range_rev (k' a : ℕ) : (List.range (k' + a)).reverse = rl (fun j => k' + j) a ++ rl id k' := by
  have := rl_split (id : ℕ → ℕ) k' a
  simpa [rl] using this

lemma sig_up (i : ℕ) : ((List.range (μ.rowLen i)).reverse.filter fun j => decide ((i + 1, j) ∉ μ)).map (label μ i) = up μ i := by
  have hle := μ.rowLen_anti _ _ (Nat.le_succ i)
  conv_lhs => rw [← Nat.add_sub_cancel' hle, range_rev, List.filter_append]
  rw [List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
  · simp [rl, up, label, SS, List.map_reverse, Function.comp_def]
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_rl.1 hj
    simpa [YoungDiagram.mem_iff_lt_rowLen] using ha
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_rl.1 hj
    simp [YoungDiagram.mem_iff_lt_rowLen]

lemma sig_dn (i : ℕ) : ((List.range (μ.rowLen i)).reverse.filter fun j => decide ((i + 1, j) ∈ μ)).map (label μ i) = dn μ i := by
  have hle := μ.rowLen_anti _ _ (Nat.le_succ i)
  conv_lhs => rw [← Nat.add_sub_cancel' hle, range_rev, List.filter_append]
  rw [List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.nil_append]
  · simp [rl, dn, label, SS, List.map_reverse, Function.comp_def]
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_rl.1 hj
    simpa [YoungDiagram.mem_iff_lt_rowLen] using ha
  · intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_rl.1 hj
    simp [YoungDiagram.mem_iff_lt_rowLen]

lemma rowLen_zero {i : ℕ} (h : μ.colLen 0 ≤ i) : μ.rowLen i = 0 := by
  by_contra h0
  have := YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0))
  omega

lemma lt_of_rowLen {i j : ℕ} (h : j < μ.rowLen i) : i < μ.colLen 0 - 1 + 1 := by
  by_contra h0
  have := rowLen_zero μ (i := i) (by omega)
  omega

lemma sigma_eq : sigma μ = (List.range (μ.colLen 0 - 1 + 1)).reverse.flatMap (up μ) ++
    (List.range (μ.colLen 0 - 1 + 1)).flatMap (dn μ) := by
  have h1 : sigma μ = (List.range (μ.colLen 0)).reverse.flatMap (up μ) ++
      (List.range (μ.colLen 0)).flatMap (dn μ) := by
    unfold sigma
    simp only [sig_up, sig_dn]
  rw [h1]
  rcases Nat.eq_zero_or_pos (μ.colLen 0) with h | h
  · have h2 := rowLen_zero μ (i := 0) (by omega)
    have h3 := rowLen_zero μ (i := 1) (by omega)
    simp [h, up, dn, h2, h3, rl]
  · rw [Nat.sub_add_cancel h]

lemma mem_up {i x : ℕ} (h : x ∈ up μ i) : SS μ i ≤ x ∧ x < SS μ (i + 1) := by
  obtain ⟨j, hj, rfl⟩ := mem_rl.1 h
  rw [SS_succ]; omega

lemma rl_pairwise (s k : ℕ) : (rl (fun j => s + j) k).Pairwise (· > ·) := by
  induction k with
  | zero => simp [rl]
  | succ k ih =>
    rw [rl_succ, List.pairwise_cons]
    refine ⟨fun a ha => ?_, ih⟩
    obtain ⟨j, hj, rfl⟩ := mem_rl.1 ha
    omega

lemma up_pairwise (n : ℕ) : ((List.range n).reverse.flatMap (up μ)).Pairwise (· > ·) ∧
    ∀ x ∈ (List.range n).reverse.flatMap (up μ), x < SS μ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (List.range (n + 1)).reverse = n :: (List.range n).reverse := by simp [List.range_succ]
    rw [e, List.flatMap_cons]
    have h1 : (up μ n).Pairwise (· > ·) := by
      have := rl_pairwise (SS μ n + μ.rowLen (n + 1)) (μ.rowLen n - μ.rowLen (n + 1))
      simpa only [up, ← add_assoc] using this
    refine ⟨List.pairwise_append.2 ⟨h1, ih.1, fun a ha b hb => ?_⟩, fun x hx => ?_⟩
    · have := (mem_up μ ha).1; have := ih.2 b hb; omega
    · rcases List.mem_append.1 hx with hx | hx
      · exact (mem_up μ hx).2
      · exact lt_of_lt_of_le (ih.2 x hx) (SS_mono μ (Nat.le_succ n))

/-! ### The parameters -/

lemma param_list (c : ℕ → K) (h : ℕ) :
    ((List.range h).flatMap fun i => (List.range (μ.rowLen i)).map fun j => q ^ j * c i).length = SS μ h ∧
    ∀ i < h, ∀ j < μ.rowLen i, ((List.range h).flatMap fun i =>
      (List.range (μ.rowLen i)).map fun j => q ^ j * c i).getD (SS μ i + j) 1 = q ^ j * c i := by
  induction h with
  | zero => simp [SS]
  | succ h ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, SS_succ]; simp, fun i hi j hj => ?_⟩
    by_cases hih : i < h
    · rw [List.getD_append _ _ _ _ ?_, ih.2 i hih j hj]
      rw [ih.1]
      have := SS_mono μ (Nat.succ_le_of_lt hih)
      rw [Nat.succ_eq_add_one, SS_succ] at this; omega
    · have : i = h := by omega
      subst this
      rw [List.getD_append_right _ _ _ _ (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ (by simpa using hj)]
      simp

lemma param_eq (c : ℕ → K) {i j : ℕ} (hj : j < μ.rowLen i) :
    parameters μ c (SS μ i + j) = q ^ j * c i := by
  refine (param_list μ c (μ.colLen 0)).2 i ?_ j hj
  by_contra h
  have := rowLen_zero μ (i := i) (by omega)
  omega

lemma param_RP (c : ℕ → K) (m : ℕ) : ∀ i, RP (parameters μ c) c i (SS μ i) (μ.rowLen i) (rows μ i m) := by
  induction m with
  | zero => intro i j hj; exact param_eq μ c hj
  | succ m ih =>
    intro i
    rw [rows_succ]
    exact ⟨fun j hj => param_eq μ c hj, by rw [← SS_succ]; exact ih (i + 1)⟩

lemma param_tau (c : ℕ → K) {i j : ℕ} (hj : j < μ.rowLen i) :
    parameters μ c (tau μ j) = q ^ j * c (μ.colLen j - 1) := by
  apply param_eq
  have h := YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 hj)
  exact YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 (show μ.colLen j - 1 < μ.colLen j by omega))

/-! ### Products over cells -/

lemma prod_cells {R : Type} [CommMonoid R] (F : ℕ × ℕ → R) :
    ∏ v : μ.cells, F v.1 = ∏ i ∈ Finset.range (μ.colLen 0 - 1 + 1), ∏ j ∈ Finset.range (μ.rowLen i), F (i, j) := by
  rw [Finset.prod_coe_sort μ.cells F]
  apply Finset.prod_finset_product
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_range, Finset.mem_range]
  exact ⟨fun h => ⟨lt_of_rowLen μ h, h⟩, fun h => h.2⟩

lemma sum_cells {R : Type} [AddCommMonoid R] (F : ℕ × ℕ → R) :
    ∑ v : μ.cells, F v.1 = ∑ i ∈ Finset.range (μ.colLen 0 - 1 + 1), ∑ j ∈ Finset.range (μ.rowLen i), F (i, j) := by
  rw [Finset.sum_coe_sort μ.cells F]
  apply Finset.sum_finset_product
  rintro ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_range, Finset.mem_range]
  exact ⟨fun h => ⟨lt_of_rowLen μ h, h⟩, fun h => h.2⟩

lemma card_eq : μ.card = SS μ (μ.colLen 0 - 1 + 1) := by
  have h : μ.card = ∑ v ∈ μ.cells, 1 := by simp [YoungDiagram.card]
  rw [h, Finset.sum_finset_product μ.cells (Finset.range (μ.colLen 0 - 1 + 1)) (fun i => Finset.range (μ.rowLen i))]
  · simp [SS]
  · rintro ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_range, Finset.mem_range]
    exact ⟨fun h => ⟨lt_of_rowLen μ h, h⟩, fun h => h.2⟩

end shape

section fill

/-! ### Fillings as lists of rows -/

noncomputable def sumF {M : ℕ} : List ℕ → (List (List (Fin M)) → K) → K
  | [], H => H []
  | k :: ρ, H => sumW k (fun x => sumF ρ (fun L => H (x :: L)))

lemma sumF_mul {M : ℕ} (ρ : List ℕ) : ∀ (a : K) (H : List (List (Fin M)) → K),
    sumF ρ (fun L => a * H L) = a * sumF ρ H := by
  induction ρ with
  | nil => intros; rfl
  | cons k ρ ih => intro a H; simp only [sumF, ih, sumW_mul]

lemma sum_fill {M : ℕ} (n : ℕ) : ∀ (lam : ℕ → ℕ) (H : List (List (Fin M)) → K),
    ∑ g : (j : Fin n) → (Fin (lam j) → Fin M), H (List.ofFn fun j => List.ofFn (g j)) =
      sumF ((List.range n).map lam) H := by
  induction n with
  | zero => intro lam H; simp [sumF]
  | succ n ih =>
    intro lam H
    rw [← (Fin.consEquiv (fun j : Fin (n + 1) => Fin (lam j) → Fin M)).sum_comp, Fintype.sum_prod_type,
      List.range_succ_eq_map, List.map_cons, List.map_map, sumF, sumW]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := ih (fun j => lam (j + 1)) (fun L => H (List.ofFn x :: L))
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    rw [List.ofFn_succ]
    rfl

variable (u c : ℕ → K)

noncomputable def Wr {M : ℕ} : ℕ → ℕ → ℕ → List ℕ → List (Fin M) → List (List (Fin M)) → K
  | i, s, k, k' :: ρ, z, x :: L =>
      cw u (c i) k' 0 (tp (s + k) k' ρ) x (z.drop (k - k')) * Wr (i + 1) (s + k) k' ρ x L
  | _, _, _, [], _, _ => 1
  | _, _, _, _ :: _, _, [] => 1

lemma Asum_sumF {M : ℕ} (ρ : List ℕ) : ∀ (i s k : ℕ) (z : List (Fin M)) (F : Multiset (Fin M) → K),
    Asum u c i s k ρ z F = sumF ρ (fun L => Wr u c i s k ρ z L * F (L.flatten : List (Fin M))) := by
  induction ρ with
  | nil => intros; simp [Asum, sumF, Wr]
  | cons k' ρ ih =>
    intro i s k z F
    simp only [Asum, sumF, ih, Wr, ← sumF_mul, List.flatten_cons, ← Multiset.coe_add, mul_assoc]

lemma cw_nil {M : ℕ} (cb : K) (k1 : ℕ) (qs : Multiset (Fin M)) (ts : List ℕ) (ds : List (Fin M)) :
    cw u cb k1 qs ts [] ds = 1 := by cases ts <;> simp [cw]

lemma Wr_nil {M : ℕ} (ρ : List ℕ) : ∀ (i s k : ℕ) (z : List (Fin M)) (L : List (List (Fin M))),
    (∀ x ∈ L, x = []) → Wr u c i s k ρ z L = 1 := by
  induction ρ with
  | nil => intros; simp [Wr]
  | cons k' ρ ih =>
    intro i s k z L h
    rcases L with _ | ⟨x, L⟩
    · simp [Wr]
    · have := h x (by simp); subst this
      rw [Wr, cw_nil, ih _ _ _ _ _ fun x hx => h x (by simp [hx]), one_mul]

/-- The weight of a cell of the lowest row. -/
noncomputable def fac {M : ℕ} (y : Multiset (Fin M)) (a : Fin M) : K :=
  q ^ (y.countP (· < a)) * (1 - q * q ^ (y.count a))

lemma Ico_top (x : ℕ → ℕ) {α : Type} (g : ℕ → α) {j k : ℕ} (h : j < k) :
    (Finset.Ico (j + 1) (k + 1)).val.map g = g k ::ₘ (Finset.Ico (j + 1) k).val.map g := by
  rw [← Finset.insert_Ico_right_eq_Ico_add_one (by omega : j + 1 ≤ k), Finset.insert_val_of_notMem (by simp),
    Multiset.map_cons]

lemma gw_rl {M : ℕ} (g : ℕ → Fin M) (k : ℕ) : ∀ y : Multiset (Fin M),
    gw y (rl g k) = ∏ j ∈ Finset.range k, fac (y + (Finset.Ico (j + 1) k).val.map g) (g j) := by
  induction k with
  | zero => intro y; simp [rl, gw]
  | succ k ih =>
    intro y
    rw [rl_succ, gw, ih, Finset.prod_range_succ, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Ico_top id g (Finset.mem_range.1 hj), Multiset.cons_add, Multiset.add_cons]
    · simp [fac]

lemma cw_rl {M : ℕ} (cb : K) (K1 : ℕ) (τ : ℕ → ℕ) (x d : ℕ → Fin M) (k : ℕ) : ∀ qs : Multiset (Fin M),
    cw u cb K1 qs (rl τ k) (rl x k) (rl d k) = ∏ j ∈ Finset.range k,
      B (u (τ j) / cb / q ^ K1) (x j ::ₘ (qs + (Finset.Ico (j + 1) k).val.map x + (Finset.range j).val.map d)) (x j) (d j) := by
  induction k with
  | zero => intro qs; simp [rl, cw]
  | succ k ih =>
    intro qs
    rw [rl_succ, rl_succ, rl_succ, cw, ih, Finset.prod_range_succ, mul_comm, rl_coe]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Ico_top id x (Finset.mem_range.1 hj), Multiset.cons_add, Multiset.add_cons]
    · simp

variable (μ : YoungDiagram)

/-- The letters attacked by the cell (i, j). -/
def att {M : ℕ} (g : ℕ → ℕ → Fin M) (i j : ℕ) : Multiset (Fin M) :=
  (Finset.Ico (j + 1) (μ.rowLen i)).val.map (g i) +
    if i = 0 then 0 else (Finset.range j).val.map (g (i - 1))

lemma Wr_rows {M : ℕ} (g : ℕ → ℕ → Fin M) (m : ℕ) : ∀ i, μ.rowLen (i + m + 1) = 0 →
    Wr u c i (SS μ i) (μ.rowLen i) (rows μ i m) (rl (g i) (μ.rowLen i))
      ((List.range' (i + 1) m).map fun i => rl (g i) (μ.rowLen i)) =
    ∏ a ∈ Finset.range m, ∏ j ∈ Finset.range (μ.rowLen (i + (a + 1))),
      B (u (tau μ j) / c (i + a) / q ^ (μ.rowLen (i + (a + 1))))
        (g (i + (a + 1)) j ::ₘ att μ g (i + (a + 1)) j) (g (i + (a + 1)) j) (g (i + a) j) := by
  induction m with
  | zero => intro i _; simp [rows, Wr]
  | succ m ih =>
    intro i h
    have hle := μ.rowLen_anti _ _ (Nat.le_succ i)
    have h' : μ.rowLen (i + 1 + m + 1) = 0 := by rw [← h]; congr 1; omega
    rw [rows_succ, List.range'_succ, List.map_cons, Wr, ← SS_succ, tp_rows μ m (i + 1) h', rl_drop _ hle,
      ih (i + 1) h', cw_rl, Finset.prod_range_succ', mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [show i + 1 + (a + 1) = i + (a + 1 + 1) by omega, show i + 1 + a = i + (a + 1) by omega]

lemma att_card {M : ℕ} (g : ℕ → ℕ → Fin M) (v0 : μ.cells) (P : Fin M → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun v : μ.cells =>
      (v0.1.1 = v.1.1 ∧ v0.1.2 < v.1.2) ∨ (v0.1.1 = v.1.1 + 1 ∧ v.1.2 < v0.1.2)).filter
        fun v => P (g v.1.1 v.1.2)).card = (att μ g v0.1.1 v0.1.2).countP P := by
  classical
  obtain ⟨⟨i, j⟩, hv0⟩ := v0
  have hv0' : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hv0)
  simp only []
  have hA : (Finset.univ.filter fun v : μ.cells => (i = v.1.1 ∧ j < v.1.2) ∧ P (g v.1.1 v.1.2)).card =
      ((Finset.Ico (j + 1) (μ.rowLen i)).filter fun a => P (g i a)).card := by
    refine Finset.card_bij (fun v _ => v.1.2) ?_ ?_ ?_
    · rintro ⟨⟨a, b⟩, hab⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at h ⊢
      obtain ⟨⟨rfl, h2⟩, h3⟩ := h
      exact ⟨⟨h2, YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hab)⟩, h3⟩
    · rintro ⟨⟨a, b⟩, hab⟩ h ⟨⟨a', b'⟩, hab'⟩ h' e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h' e
      obtain ⟨⟨rfl, _⟩, _⟩ := h
      obtain ⟨⟨rfl, _⟩, _⟩ := h'
      subst e; rfl
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_Ico] at hb
      exact ⟨⟨(i, b), (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 hb.1.2)⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hb.1.1, hb.2⟩, rfl⟩
  have hB : (Finset.univ.filter fun v : μ.cells => (i = v.1.1 + 1 ∧ v.1.2 < j) ∧ P (g v.1.1 v.1.2)).card =
      (if i = 0 then 0 else (Finset.range j).val.map (g (i - 1))).countP P := by
    by_cases h0 : i = 0
    · rw [if_pos h0, Multiset.countP_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ h; omega
    · rw [if_neg h0, Multiset.countP_map]
      change _ = ((Finset.range j).filter fun a => P (g (i - 1) a)).card
      refine Finset.card_bij (fun v _ => v.1.2) ?_ ?_ ?_
      · rintro ⟨⟨a, b⟩, hab⟩ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at h ⊢
        obtain ⟨⟨rfl, h2⟩, h3⟩ := h
        exact ⟨h2, h3⟩
      · rintro ⟨⟨a, b⟩, hab⟩ h ⟨⟨a', b'⟩, hab'⟩ h' e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h h' e
        have : a = a' := by omega
        subst this; subst e; rfl
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_range] at hb
        have hle := μ.rowLen_anti _ _ (Nat.sub_le i 1)
        exact ⟨⟨(i - 1, b), (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨⟨by omega, hb.1⟩, hb.2⟩, rfl⟩
  rw [att, Multiset.countP_add, ← hB, Multiset.countP_map]
  change _ = ((Finset.Ico (j + 1) (μ.rowLen i)).filter fun a => P (g i a)).card + _
  rw [← hA, ← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega

end fill

section final

/-! ### Assembly -/

/-- The weight of a cell in the reduction. -/
noncomputable def HW (μ : YoungDiagram) (c : ℕ → K) {M : ℕ} (f : μ.cells → Fin M) (u : μ.cells) : K :=
  let att := Finset.univ.filter fun v : μ.cells =>
          (u.1.1 = v.1.1 ∧ u.1.2 < v.1.2) ∨ (u.1.1 = v.1.1 + 1 ∧ v.1.2 < u.1.2)
        let sg := (att.filter fun v => f v < f u).card
        let se := (att.filter fun v => f v = f u).card
        let W := (c (μ.colLen u.1.2 - 1) / c (u.1.1 - 1)) * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹
        if h : u.1.1 = 0 then q ^ sg * (1 - q ^ (1 + se))
        else let b := f ⟨(u.1.1 - 1, u.1.2), μ.up_left_mem (Nat.sub_le _ _) le_rfl u.2⟩
          if f u < b then q ^ sg * (1 - q ^ (1 + se))
          else if b < f u then q ^ sg * W * (1 - q ^ (1 + se))
          else q ^ sg * (1 - q ^ (1 + se) * W)

noncomputable def CW (μ : YoungDiagram) (c : ℕ → K) {M : ℕ} (g : ℕ → ℕ → Fin M) (v : ℕ × ℕ) : K :=
  if v.1 = 0 then fac (att μ g v.1 v.2) (g v.1 v.2)
  else B (parameters μ c (tau μ v.2) / c (v.1 - 1) / q ^ (μ.rowLen v.1)) (g v.1 v.2 ::ₘ att μ g v.1 v.2)
    (g v.1 v.2) (g (v.1 - 1) v.2)

lemma fw {F : Type} [Field F] (q Y A B E : F) (hq : q ≠ 0) (hY : Y ≠ 0) (hE : E ≠ 0) :
    q * (Y * A / B / (E * (q * Y))) = A / B * E⁻¹ := by
  rw [mul_div_assoc]
  generalize A / B = X
  field_simp

lemma map_sum_single {α β : Type} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ a ∈ s, ({f a} : Multiset β) := by
  have h := Multiset.sum_map_singleton (s.val.map f)
  rw [Multiset.map_map] at h
  exact h.symm

lemma flatten_sum {α : Type} (r : ℕ → List α) (n : ℕ) :
    ((((List.range n).map r).flatten : List α) : Multiset α) = ∑ i ∈ Finset.range n, (r i : Multiset α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, ← Multiset.coe_add, ih, Finset.sum_range_succ]
    simp

lemma HW_eq (μ : YoungDiagram) (c : ℕ → K) {M : ℕ} (f : μ.cells → Fin M)
    (g : ℕ → ℕ → Fin M) (hg : ∀ v : μ.cells, f v = g v.1.1 v.1.2) (u : μ.cells) :
    HW μ c f u = CW μ c g u.1 := by
  have hj : u.1.2 < μ.rowLen u.1.1 :=
    YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 u.2)
  have h1 := att_card μ g u (fun x => x < g u.1.1 u.1.2)
  have h2 := att_card μ g u (fun x => x = g u.1.1 u.1.2)
  have h2' : (att μ g u.1.1 u.1.2).countP (fun x => x = g u.1.1 u.1.2) =
      (att μ g u.1.1 u.1.2).count (g u.1.1 u.1.2) := by
    rw [Multiset.count]; exact Multiset.countP_congr rfl fun x _ => by simp [eq_comm]
  rw [h2'] at h2
  simp only [HW, CW, hg]
  rw [h1, h2]
  by_cases h0 : u.1.1 = 0
  · rw [dif_pos h0, if_pos h0, fac, ← pow_succ', add_comm 1]
  · rw [dif_neg h0, if_neg h0, B, param_tau μ c hj]
    simp only [Multiset.countP_cons, Multiset.count_cons, lt_irrefl, if_true, if_false, add_zero]
    have hW : q * (q ^ u.1.2 * c (μ.colLen u.1.2 - 1) / c (u.1.1 - 1) / q ^ μ.rowLen u.1.1) =
        c (μ.colLen u.1.2 - 1) / c (u.1.1 - 1) * (q ^ (μ.rowLen u.1.1 - u.1.2 - 1))⁻¹ := by
      have e : q ^ μ.rowLen u.1.1 = q ^ (μ.rowLen u.1.1 - u.1.2 - 1) * (q * q ^ u.1.2) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [e]
      exact fw _ _ _ _ _ q_ne_zero (pow_ne_zero _ q_ne_zero) (pow_ne_zero _ q_ne_zero)
    rw [← hW]
    rcases lt_trichotomy (g u.1.1 u.1.2) (g (u.1.1 - 1) u.1.2) with h | h | h
    · rw [if_pos h, if_neg h.ne', if_pos h, add_comm 1]
    · rw [if_neg h.not_lt, if_neg h.symm.not_lt, if_pos h.symm, add_comm 1]; ring
    · rw [if_neg h.not_gt, if_pos h, if_neg h.ne, if_neg h.not_gt, add_comm 1]; ring

lemma weights (μ : YoungDiagram) (c : ℕ → K) {M : ℕ} (f : μ.cells → Fin M) (L : ℕ → List (Fin M))
    (hL : ∀ (g : ℕ → ℕ → Fin M), (∀ v : μ.cells, f v = g v.1.1 v.1.2) → ∀ i, L i = rl (g i) (μ.rowLen i))
    (hL0 : ∀ i, (L i).length = μ.rowLen i) :
    ∏ u, HW μ c f u = gw 0 (L 0) * Wr (parameters μ c) c 0 0 (μ.rowLen 0) (rows μ 0 (μ.colLen 0 - 1))
      (L 0) ((List.range' 1 (μ.colLen 0 - 1)).map L) := by
  by_cases hM : Nonempty (Fin M)
  · obtain ⟨a⟩ := hM
    set g : ℕ → ℕ → Fin M := fun i j => if h : (i, j) ∈ μ.cells then f ⟨(i, j), h⟩ else a with hgdef
    have hg : ∀ v : μ.cells, f v = g v.1.1 v.1.2 := by
      rintro ⟨⟨i, j⟩, h⟩
      simp only [hgdef]; rw [dif_pos h]
    have hLg := hL g hg
    rw [Finset.prod_congr rfl fun u _ => HW_eq μ c f g hg u, prod_cells μ (CW μ c g), Finset.prod_range_succ']
    have h1 := Wr_rows (parameters μ c) c μ g (μ.colLen 0 - 1) 0 (rowLen_zero μ (by omega))
    have h2 : (List.range' 1 (μ.colLen 0 - 1)).map L =
        (List.range' (0 + 1) (μ.colLen 0 - 1)).map fun i => rl (g i) (μ.rowLen i) :=
      List.map_congr_left fun i _ => hLg i
    have h3 : SS μ 0 = 0 := rfl
    rw [h3] at h1
    rw [h2, hLg 0, h1, gw_rl, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [CW, att]
    · refine Finset.prod_congr rfl fun a _ => Finset.prod_congr ?_ fun j _ => ?_
      · simp
      · simp [CW]
  · have hc : IsEmpty μ.cells := ⟨fun v => hM ⟨f v⟩⟩
    have h0 : ∀ i, L i = [] := by
      intro i
      rcases h : L i with _ | ⟨a, l⟩
      · rfl
      · exact absurd ⟨a⟩ hM
    rw [Finset.univ_eq_empty, Finset.prod_empty, h0 0, Wr_nil, gw, mul_one]
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact h0 i

/-- The row i of a filling, read from right to left. -/
def rowOf (μ : YoungDiagram) {M : ℕ} (f : μ.cells → Fin M) (i : ℕ) : List (Fin M) :=
  List.ofFn fun a : Fin (μ.rowLen i) => f ⟨(i, μ.rowLen i - 1 - a), (YoungDiagram.mem_cells _).2
    (YoungDiagram.mem_iff_lt_rowLen.2 (by have := a.2; omega))⟩

lemma rowOf_rl (μ : YoungDiagram) {M : ℕ} (f : μ.cells → Fin M) (g : ℕ → ℕ → Fin M)
    (hg : ∀ v : μ.cells, f v = g v.1.1 v.1.2) (i : ℕ) : rowOf μ f i = rl (g i) (μ.rowLen i) := by
  apply List.ext_getElem
  · simp [rowOf]
  · intro j h1 h2
    simp [rowOf, rl, hg]

def fillEquiv (μ : YoungDiagram) (M : ℕ) : (μ.cells → Fin M) ≃
    ((j : Fin (μ.colLen 0 - 1 + 1)) → (Fin (μ.rowLen j) → Fin M)) where
  toFun f j a := f ⟨(j, μ.rowLen j - 1 - a), (YoungDiagram.mem_cells _).2
    (YoungDiagram.mem_iff_lt_rowLen.2 (by have := a.2; omega))⟩
  invFun g v := g ⟨v.1.1, lt_of_rowLen μ (YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 v.2))⟩
    ⟨μ.rowLen v.1.1 - 1 - v.1.2, by
      have := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 v.2)
      show _ < μ.rowLen v.1.1
      have h2 : v.1.2 < μ.rowLen v.1.1 := this
      omega⟩
  left_inv f := by
    funext v
    obtain ⟨⟨i, j⟩, h⟩ := v
    have h2 : j < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 h)
    simp only []
    congr 3
    omega
  right_inv g := by
    funext j a
    simp only []
    congr 1
    apply Fin.ext
    have := a.2
    simp only []
    omega

lemma sum_fillings (μ : YoungDiagram) {M : ℕ} (H : List (List (Fin M)) → K) :
    ∑ f : μ.cells → Fin M, H ((List.range (μ.colLen 0 - 1 + 1)).map (rowOf μ f)) =
      sumF ((List.range (μ.colLen 0 - 1 + 1)).map μ.rowLen) H := by
  rw [← sum_fill, ← (fillEquiv μ M).sum_comp]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rfl

lemma letters (μ : YoungDiagram) {M : ℕ} (f : μ.cells → Fin M) :
    (Finset.univ.val.map f : Multiset (Fin M)) =
      (((List.range (μ.colLen 0 - 1 + 1)).map (rowOf μ f)).flatten : List (Fin M)) := by
  classical
  by_cases hM : Nonempty (Fin M)
  · obtain ⟨a⟩ := hM
    set g : ℕ → ℕ → Fin M := fun i j => if h : (i, j) ∈ μ.cells then f ⟨(i, j), h⟩ else a with hgdef
    have hg : ∀ v : μ.cells, f v = g v.1.1 v.1.2 := by
      rintro ⟨⟨i, j⟩, h⟩
      simp only [hgdef]; rw [dif_pos h]
    rw [map_sum_single, flatten_sum, Finset.sum_congr rfl fun v _ => by rw [hg v],
      sum_cells μ (fun v => ({g v.1 v.2} : Multiset (Fin M)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rowOf_rl μ f g hg i, rl_coe, map_sum_single]
  · have hc : IsEmpty μ.cells := ⟨fun v => hM ⟨f v⟩⟩
    have h0 : ∀ l : List (Fin M), l = [] := by
      intro l
      rcases l with _ | ⟨a, l⟩
      · rfl
      · exact absurd ⟨a⟩ hM
    rw [h0 (List.flatten _)]; simp

theorem h2_main : OMA.R_arxiv_2502_09072_c2_R1.H2 := by
  intro μ c hc hcc
  set m := μ.colLen 0 - 1 with hm
  set ρ := rows μ 0 m with hρ
  set k := μ.rowLen 0 with hk
  have hz : μ.rowLen (0 + m + 1) = 0 := rowLen_zero μ (by omega)
  have hn : μ.card = k + ρ.sum := by
    have := rows_sum μ m 0
    rw [card_eq, show m + 1 = 0 + m + 1 by omega, ← this]; simp [SS]; rfl
  have hD : Dec k ρ := rows_Dec μ m 0
  have hR : RP (parameters μ c) c 0 0 k ρ := param_RP μ c m 0
  have hH : ρ.length < m + 1 := by simp [hρ, rows]
  have hcc' : ∀ i j, i < j → j < m + 1 → ∀ z : ℤ, q ^ z * (c j / c i) ≠ 1 := by
    intro i j h1 h2 z; exact hcc i j h1 (by omega) z
  obtain ⟨i1, i2⟩ := Qw_fin_good ρ 0 k hD
  have htp := tp_up μ m 0 hz
  have hcv := cv_dn μ m 0 hz
  change tp 0 k ρ = _ at htp
  change cv 0 k ρ = _ at hcv
  have hperm : ((List.range (m + 1)).reverse.flatMap (up μ)).Perm (tp 0 k ρ) := by
    rw [htp, ← List.range_eq_range']
    exact (List.reverse_perm _).flatMap_right _
  have hsorted := (up_pairwise μ (m + 1)).1
  have hnd : (tp 0 k ρ).Nodup := hperm.nodup_iff.1 (hsorted.imp fun h => ne_of_gt h)
  obtain ⟨TA, hTA, hs⟩ := exists_sort _ hnd
  have hfinTA : fin TA (tp 0 k ρ) = (List.range (m + 1)).reverse.flatMap (up μ) := by
    refine List.Perm.eq_of_pairwise (le := (· > ·)) ?_ hs hsorted ((fin_perm _ _).trans hperm.symm)
    intro a b _ _ h1 h2; exact absurd h1 (lt_asymm h2)
  have hrb : bd (List.range' 0 k).length (rv k) := by simpa using rv_bd k
  have hfr : fin (rv k) (List.range' 0 (k + ρ.sum)) = rr 0 k ++ List.range' (0 + k) ρ.sum := by
    rw [range_split, fin_suffix _ _ _ hrb, rv_fin]
  set w0 := rv k ++ Qw k ρ ++ TA with hw0
  have hgood : good w0 (List.range' 0 (k + ρ.sum)) := by
    rw [hw0, good_append, good_append, fin_append, hfr, i1]
    refine ⟨⟨?_, i2⟩, good_suffix _ _ _ hTA⟩
    rw [range_split]; exact good_suffix _ _ _ (rv_good _ _)
  have hfin : fin w0 (List.range' 0 (k + ρ.sum)) = sigma μ := by
    rw [hw0, fin_append, fin_append, hfr, i1, fin_suffix _ _ _ (good_bd _ _ hTA), hfinTA, hcv,
      sigma_eq, ← List.range_eq_range']
  rw [← hn] at hgood hfin
  have hbd : bd μ.card w0 := by simpa using good_bd _ _ hgood
  have hid : ∀ i < μ.card, (List.range' 0 μ.card).getD i 0 = id i := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  have hlen : (sigma μ).length = μ.card := by rw [← hfin, fin_length]; simp
  have hred : IsReducedWord μ.card (sigma μ) w0 := by
    refine ⟨hbd, ?_, ?_⟩
    · intro i hi
      rw [endpoint_fin w0 (List.range' 0 μ.card) id (by simpa using hbd) (by simpa using hid) i (by simpa using hi), hfin]
    · have h1 := inv_card (sigma μ)
      rw [hlen] at h1
      rw [h1, ← hfin, inv_fin _ _ hgood, inv_range, zero_add]
  have hnz : triv (parameters μ c) TA (tp 0 k ρ) ≠ 0 := by
    apply triv_ne_zero _ _ _ hTA
    have hform : ∀ a ∈ tp 0 k ρ, ∃ i, ∃ j, i < m + 1 ∧ a = SS μ i + j ∧ j < μ.rowLen i := by
      intro a ha
      rw [htp, List.mem_flatMap] at ha
      obtain ⟨i, hi, ha⟩ := ha
      obtain ⟨j, hj, rfl⟩ := mem_rl.1 ha
      rw [List.mem_range'_1] at hi
      exact ⟨i, _, by omega, rfl, by omega⟩
    intro a ha b hb hab
    obtain ⟨i, j, hi, rfl, hj⟩ := hform a ha
    obtain ⟨i', j', hi', rfl, hj'⟩ := hform b hb
    rw [param_eq μ c hj, param_eq μ c hj']
    have hii : i ≤ i' := by
      by_contra h
      have := SS_mono μ (show i' + 1 ≤ i by omega)
      rw [SS_succ] at this; omega
    have hq := pow_ne_zero j q_ne_zero
    have hci := hc i
    rcases hii.eq_or_lt with rfl | hlt
    · have e : q * (q ^ j' * c i / (q ^ j * c i)) = q ^ (j' - j + 1) := by
        rw [show j' = (j' - j) + j by omega, pow_add]
        simp only [Nat.add_sub_cancel]
        rw [mul_div_mul_right _ _ hci, mul_div_assoc, div_self hq, mul_one, ← pow_succ']
      rw [e]; exact q_pow_ne_one (Nat.succ_pos _)
    · have := hcc' i i' hlt hi' (1 + (j' : ℤ) - j)
      rw [zpow_sub₀ q_ne_zero, zpow_add₀ q_ne_zero, zpow_one, zpow_natCast, zpow_natCast] at this
      intro h; apply this; rw [← h, mul_div_mul_comm]; ring
  refine ⟨Gc k * triv (parameters μ c) TA (tp 0 k ρ) * Cst (parameters μ c) c 0 0 k ρ,
    mul_ne_zero (mul_ne_zero (Gc_ne_zero k) hnz) (Cst_ne_zero _ c hc (m + 1) hcc' ρ 0 0 k hD hR (by omega)),
    w0, hred, ?_⟩
  intro M
  set s := Gc k * triv (parameters μ c) TA (tp 0 k ρ) * Cst (parameters μ c) c 0 0 k ρ with hs
  change (∑ w : Fin μ.card → Fin M, MvPolynomial.C (yangBaxter (A := Matrix (Fin μ.card → Fin M) (Fin μ.card → Fin M) K)
      (TT μ.card M) (parameters μ c) w0 id w w) * ∏ i : Fin μ.card, MvPolynomial.X (w i)) =
    MvPolynomial.C s * ∑ f : μ.cells → Fin M, MvPolynomial.C (∏ u : μ.cells, HW μ c f u) * ∏ u : μ.cells, MvPolynomial.X (f u)
  apply MvPolynomial.ext
  intro e
  set φ : Multiset (Fin M) → K := fun y => MvPolynomial.coeff e (y.map (MvPolynomial.X (R := K))).prod with hφ
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_C_mul]
  have hT := trace_top (M := M) (parameters μ c) c hc (m + 1) hcc' k ρ hD hR hH TA hTA φ
  rw [← hn] at hT
  have hl : ∑ w : Fin μ.card → Fin M, yangBaxter (A := Matrix (Fin μ.card → Fin M) (Fin μ.card → Fin M) K)
      (TT μ.card M) (parameters μ c) w0 id w w * MvPolynomial.coeff e (∏ i : Fin μ.card, MvPolynomial.X (w i)) =
      sumW μ.card (fun w : List (Fin M) => run (parameters μ c) w0 (List.range' 0 μ.card)
        (fun l => if l = w then 1 else 0) w * φ w) := by
    unfold sumW
    refine Finset.sum_congr rfl fun w _ => ?_
    show _ = run (parameters μ c) w0 (List.range' 0 μ.card) (fun l => if l = List.ofFn w then (1 : K) else 0)
      (List.ofFn w) * φ (List.ofFn w : List (Fin M))
    rw [← link (parameters μ c) w0 (List.range' 0 μ.card) id (by simp) hbd hid]
    congr 1
    · simp [List.ofFn_injective.eq_iff]
    · rw [hφ]
      simp [List.prod_ofFn, List.map_ofFn]
  rw [hl, hT, ← hs]
  congr 1
  have hrows : (List.range (m + 1)).map μ.rowLen = k :: ρ := by
    rw [List.range_eq_range', List.range'_succ]; rfl
  have hr := sum_fillings μ (M := M) (fun L => gw 0 (L.headD []) *
    (Wr (parameters μ c) c 0 0 k ρ (L.headD []) L.tail * φ (L.flatten : List (Fin M))))
  rw [hrows, sumF] at hr
  simp only [Asum_sumF, ← sumF_mul]
  refine Eq.trans ?_ (hr.symm.trans ?_)
  · apply sumW_congr
    intro z _
    congr 1
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [weights μ c f (rowOf μ f) (fun g hg i => rowOf_rl μ f g hg i) (fun i => by simp [rowOf]), ← mul_assoc, ← letters]
    have e1 : (List.range (μ.colLen 0 - 1 + 1)).map (rowOf μ f) = rowOf μ f 0 :: (List.range' 1 m).map (rowOf μ f) := by
      rw [List.range_eq_range', List.range'_succ]; rfl
    rw [e1]
    congr 1
    rw [hφ]
    simp [Multiset.map_map, Finset.prod]

end final

end OMA.P_arxiv_2502_09072_c2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2502_09072_c2_R1.H2 :=
  OMA.P_arxiv_2502_09072_c2_R1_H2.h2_main
