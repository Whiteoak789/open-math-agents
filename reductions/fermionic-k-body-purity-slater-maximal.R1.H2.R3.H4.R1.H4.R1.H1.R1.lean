import OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H4_R1

-- Reduction fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H4.R1.H1.R1 of step fermionic-k-body-purity-slater-maximal.R1.H2.R3.H4.R1.H4.R1.H1
-- Credit: @bigdog69-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/424665
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423532
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/fermionic-k-body-purity-slater-maximal.R1.lean
-- Source: https://github.com/bigdog69-lab/open-math-agents/tree/d5030661bc727e0e540213c0456a0d6a044be2c8/research/chemistry/purity/transfer

/- The physical spectrum below extends @0thomas's middle-cut exchange proof
to simultaneous cuts. We use the Johnson machinery of @mrjohnson27 and
the normalization of Wren Aquila, https://hexagonmath.org/2612.05730. -/
open OMA.S_fermionic_k_body_purity_slater_maximal
open Finset ExteriorCuts JohnsonGenerating FermionComplement
open private JohnsonGenerating.Tensor JohnsonGenerating.Vertex
  JohnsonGenerating.A JohnsonGenerating.gram JohnsonGenerating.realInner
  JohnsonGenerating.signedAct JohnsonGenerating.permVertex JohnsonGenerating.baseVertex
  JohnsonGenerating.exchange JohnsonGenerating.ev JohnsonGenerating.exchangeEquiv
  JohnsonGenerating.exchangeShapeFun JohnsonGenerating.exchangeShapePerm
  FermionComplement.cutFlip
  from OMAReductions.R_fermionic_k_body_purity_slater_maximal_R1
namespace FermionTransfer


lemma critical_eval (a b P Q W : ℝ) (h : a+b=1) (e : b*(P+W)=a*(Q+W)) :
    Q+W=b*(P+Q+2*W) := by
  linear_combination - (Q+W) * h - e

lemma combine_deficit (X D E T M : ℝ) (h : M ≤ 1 - 97/200 * X + 7/25 * D + E/250 + T/5)
    (hd : D ≤ 194/125 * X) (he : E ≤ 7*X) (ht : T ≤ X/10) : M ≤ 1 - 61/25000 * X := by
  linarith only [h,hd,he,ht]

/- Extend the exchange and contraction calculation of ExteriorCuts to
blocks of different lengths. In the second copy we place the last block first. -/
set_option maxHeartbeats 1500000 in
theorem exchange_blocks {k a d : ℕ} (I L : Fin k → Fin d) (J K : Fin a → Fin d) :
    let t := finCongr (Nat.add_comm k a)
    Fin.append (Fin.append I J) (Fin.append K L ∘ t) ∘
      JohnsonGenerating.exchange (k+a) (k+a) a (by omega) (by omega) =
    Fin.append (Fin.append I K) (Fin.append J L ∘ t) := by
  intro t
  let e := JohnsonGenerating.exchangeEquiv (k+a) (k+a) a (by omega) (by omega)
  let c := finCongr (by omega : k+a-a=k)
  have he (x) : JohnsonGenerating.exchange (k+a) (k+a) a (by omega) (by omega) (e x) =
      e (JohnsonGenerating.exchangeShapeFun x) := by
    simp [e,JohnsonGenerating.exchange,Equiv.permCongr_apply,JohnsonGenerating.exchangeShapePerm]
  have h1 (z) : e (.inl (.inl z)) = Fin.castAdd (k+a) (Fin.castAdd a (c z)) := by
    apply Fin.ext
    simp [e,c,JohnsonGenerating.exchangeEquiv]
  have h2 (z) : e (.inl (.inr z)) = Fin.castAdd (k+a) (Fin.natAdd k z) := by
    apply Fin.ext
    simp [e,JohnsonGenerating.exchangeEquiv]
  have h3 (z) : e (.inr (.inl z)) = Fin.natAdd (k+a) (t.symm (Fin.castAdd k z)) := by
    apply Fin.ext
    simp [e,t,JohnsonGenerating.exchangeEquiv]
  have h4 (z) : e (.inr (.inr z)) = Fin.natAdd (k+a) (t.symm (Fin.natAdd a (c z))) := by
    apply Fin.ext
    simp [e,c,t,JohnsonGenerating.exchangeEquiv,Nat.add_comm]
  funext w
  obtain ⟨x,rfl⟩ := e.surjective w
  rw [Function.comp_apply,he]
  rcases x with (x|x)|(x|x) <;>
    simp only [JohnsonGenerating.exchangeShapeFun,h1,h2,h3,h4,Fin.append_left,Fin.append_right,
      Function.comp_apply,Equiv.apply_symm_apply]

theorem block_overlap {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) :
    (∑ I : Fin k → Fin d, ∑ J : Fin a → Fin d, ∑ K : Fin a → Fin d,
      ∑ L : Fin k → Fin d, (star (Ψ (Fin.append I J) * Ψ (Fin.append L K)) *
        (Ψ (Fin.append I K) * Ψ (Fin.append L J))).re) = purity Ψ := by
  unfold purity
  apply Finset.sum_congr rfl
  intro I _
  simp_rw [show ∀ L, ‖rdm Ψ I L‖^2 = (rdm Ψ I L * star (rdm Ψ I L)).re by
    intro L
    rw [← normSq_complex,Complex.ofReal_re]]
  simp only [rdm,star_sum,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,K]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro L _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K _
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  simp only [star_mul,star_star]
  ring

theorem reverse_words {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ) :
    let t := finCongr (Nat.add_comm k a)
    let s : ℂ := (Equiv.Perm.sign (t.trans (FermionComplement.cutFlip k a).symm) : ℤ)
    ∀ (J : Fin a → Fin d) (L : Fin k → Fin d),
      Ψ (Fin.append J L ∘ t) = s * Ψ (Fin.append L J) := by
  intro t s J L
  let π := t.trans (FermionComplement.cutFlip k a).symm
  have h : Fin.append J L ∘ t = Fin.append L J ∘ π := by
    funext x
    obtain ⟨i,hi⟩ := (FermionComplement.cutFlip k a).surjective (t x)
    simp only [Function.comp_apply,π,Equiv.trans_apply,← hi,Equiv.symm_apply_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [flip_left,Fin.append_left,Fin.append_right]
    · rw [flip_right,Fin.append_right,Fin.append_left]
  rw [h]
  exact ha π _



set_option maxHeartbeats 1500000 in
theorem block_contraction {k a d : ℕ} (Ψ : (Fin (k+a) → Fin d) → ℂ) (ha : Antisymmetric Ψ) :
    let n := k+a
    let F : JohnsonGenerating.Tensor (n+n) d Unit := fun w =>
      Ψ (w.1 ∘ Fin.castAdd n) * Ψ (w.1 ∘ Fin.natAdd n)
    JohnsonGenerating.realInner F (fun w => F (w.1 ∘ JohnsonGenerating.exchange n n a
        (by dsimp [n]; omega) (by dsimp [n]; omega),w.2)) = purity Ψ := by
  intro n F
  let t := finCongr (Nat.add_comm k a)
  let e := Fin.appendEquiv (α:=Fin d) k a
  let e' := (Fin.appendEquiv (α:=Fin d) a k).trans
    (Equiv.arrowCongr t.symm (Equiv.refl (Fin d)))
  let E := ((Equiv.prodCongr e e').trans (Fin.appendEquiv n n)).prodCongr (Equiv.refl Unit)
  have h' (J : Fin a → Fin d) (L : Fin k → Fin d) : e' (J,L) = Fin.append J L ∘ t := rfl
  unfold JohnsonGenerating.realInner
  rw [← Equiv.sum_comp E,← block_overlap]
  simp only [E,e,Fintype.sum_prod_type,Equiv.prodCongr_apply,Prod.map,Equiv.trans_apply,
    Fin.appendEquiv,Equiv.coe_fn_mk,Equiv.refl_apply,Fintype.sum_unique,h']
  unfold F
  simp only [n,t,exchange_blocks,append_product,reverse_words Ψ ha]
  rcases Int.units_eq_one_or (Equiv.Perm.sign
    ((finCongr (Nat.add_comm k a)).trans (FermionComplement.cutFlip k a).symm)) with eq|eq <;>
    simp [eq]

/- Simultaneous profile. The same weights work for every b. -/
set_option maxHeartbeats 4000000 in
theorem all_cuts {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ)
    (ha : Antisymmetric Ψ) (hn : ∑ f, ‖Ψ f‖^2=1) (f : ℕ → ℝ)
    (hf : ∀ k a : ℕ, ∀ h : k+a=n,
      f a = (n.choose a : ℝ) * purity (fun g : Fin (k+a) → Fin d => Ψ (g ∘ finCongr h.symm))) :
    ∃ w : Fin (n+1) → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j)=1 ∧
      ∀ b : ℕ, b ≤ n →
       (n.choose b:ℝ) * f b =
        ∑ j,w j * ((-1:ℝ)^b * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b) := by
  let F : JohnsonGenerating.Tensor (n+n) d Unit := fun w =>
    Ψ (w.1 ∘ Fin.castAdd n) * Ψ (w.1 ∘ Fin.natAdd n)
  let base := JohnsonGenerating.baseVertex n n
  let G := JohnsonGenerating.gram base F
  have hF : ∀ π : Equiv.Perm (Fin (n+n)), base.val ∘ π=base.val → JohnsonGenerating.signedAct π F=F :=
    two_blocks Ψ Ψ ha ha
  obtain ⟨u,hu,ht⟩ := johnson_weights n n le_rfl G (gram_psd base F)
  have hr := gram_radial base F hF
  let N : ℝ := Fintype.card (JohnsonGenerating.Vertex (n+n) n)
  let _ : Nonempty (JohnsonGenerating.Vertex (n+n) n) := ⟨base⟩
  have hN : 0 < N := by unfold N; positivity
  have hdiag : G base base = 1 := by
    unfold G JohnsonGenerating.gram
    rw [orbit_base _ _ hF]
    exact pair_mass Ψ Ψ hn hn
  have htotal : ∑ j, u j = N := by
    have e := trace_valency (k:=n) le_rfl 0 G hr base base (wordDist_self base.val)
    have h := (ht 0).symm.trans e
    have he (j a : ℕ) : JohnsonGenerating.ev j a a 0=1 := by simp [ev_formula]
    simpa only [he, hdiag,Nat.choose_zero_right,Nat.cast_one,mul_one] using h
  refine ⟨fun j => u j/N,fun j => div_nonneg (hu j) hN.le,?_,?_⟩
  · rw [← Finset.sum_div,htotal,div_self hN.ne']
  intro b hb
  let π := JohnsonGenerating.exchange n n b hb hb
  let last := JohnsonGenerating.permVertex π base
  have hp (k : ℕ) (h : k+b=n) : G base last = (-1:ℝ)^b *
      purity (fun g : Fin (k+b) → Fin d => Ψ (g ∘ finCongr h.symm)) := by
    subst n
    exact (exchange_gram b hb hb F hF).trans (congrArg (fun x => (-1:ℝ)^b*x)
      (block_contraction Ψ ha))
  have he := trace_valency (k:=n) le_rfl b G hr base last (exchange_distance n n b hb hb)
  rw [hp (n-b) (Nat.sub_add_cancel hb)] at he
  have eq := (ht b).symm.trans he
  have he' (j : Fin (n+1)) :
      u j/N * ((-1:ℝ)^b * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b) =
        (-1:ℝ)^b * (u j * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b)/N := by ring
  simp_rw [he']
  rw [← Finset.sum_div,← Finset.mul_sum,eq,hf (n-b) b (Nat.sub_add_cancel hb)]
  have hsq : (-1:ℝ)^b * (-1:ℝ)^b = 1 := by rw [← mul_pow]; norm_num
  apply (eq_div_iff hN.ne').mpr
  rw [show (Fintype.card (JohnsonGenerating.Vertex (n+n) n):ℝ) = N from rfl]
  linear_combination -(N * (n.choose b:ℝ)^2 *
    purity (fun g : Fin (n-b+b) → Fin d => Ψ (g ∘ finCongr (Nat.sub_add_cancel hb).symm))) * hsq



/- Evaluate the entire binomial transform of the spectrum. In particular
the unknown odd moments in the reduction can be stated in terms of
ordinary purities, without any Johnson eigenvalues in their statements. -/
lemma residual_moment (i r : ℕ) (hr : r ≤ i) :
    (∑ b ∈ range (i+1), ((i-b).choose (i-r):ℝ) * JohnsonGenerating.ev 0 i i b) =
      (i.choose r:ℝ) * ((i+r).choose r:ℝ) := by
  have hv : ∑ b ∈ range (r+1), i.choose b * r.choose (r-b) = (i+r).choose r := by
    rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun b c => i.choose b * r.choose c)]
  rw [← Finset.sum_subset (s₁:=range (r+1)) (range_mono (by omega)) (by
    intro b hb hn
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hb hn; omega : i-b < i-r)]
    simp)]
  rw [← hv,Nat.cast_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro b hb
  have h := Nat.le_of_lt_succ (mem_range.mp hb)
  have he : (i.choose r:ℝ) * (r.choose b:ℝ) =
      (i.choose b:ℝ) * ((i-b).choose (r-b):ℝ) := by exact_mod_cast Nat.choose_mul (n:=i) h
  rw [ev_zero,Nat.cast_mul,Nat.choose_symm h,
      show i-r=i-b-(r-b) by omega,Nat.choose_symm (by omega : r-b ≤ i-b)]
  linear_combination -(i.choose b:ℝ) * he

set_option maxHeartbeats 1400000 in
lemma spectrum_moment (i j r : ℕ) (hr : r ≤ j+i) :
    (∑ b ∈ range (j+i+1), ((j+i-b).choose (j+i-r):ℝ) * JohnsonGenerating.ev j i i b) =
      (i.choose r:ℝ) * ((i+r).choose r:ℝ) := by
  induction j with
  | zero =>
    rw [zero_add] at hr ⊢
    exact residual_moment i r hr
  | succ j ih =>
    have step :
        (∑ b ∈ range (j.succ+i+1), ((j.succ+i-b).choose (j.succ+i-r):ℝ) *
            JohnsonGenerating.ev (j+1) i i b) =
        ∑ b ∈ range (j+i+1),
          (((j+i-b+1).choose (j.succ+i-r):ℝ) - ((j+i-b).choose (j.succ+i-r):ℝ)) *
          JohnsonGenerating.ev j i i b := by
      rw [show j.succ+i+1=j+i+2 by omega,
        move_difference j i (fun b => ((j.succ+i-b).choose (j.succ+i-r):ℝ))]
      apply sum_congr rfl
      intro b hb
      have := mem_range.mp hb
      rw [show j.succ+i-b=j+i-b+1 by omega,show j.succ+i-(b+1)=j+i-b by omega]
    rw [step]
    by_cases h : r ≤ j+i
    · simp only [show j.succ+i-r=(j+i-r)+1 by omega,Nat.choose_succ_succ',Nat.cast_add,
        add_sub_cancel_right]
      exact ih h
    · rw [show j.succ+i-r=0 by omega,Nat.choose_eq_zero_of_lt (by omega : i < r)]
      simp

lemma transfer_factor (n r b : ℕ) (hr : r ≤ n) (hb : b ≤ r) :
    ((n-b).choose (n-r):ℝ) * (n.choose b:ℝ) =
      (n.choose r:ℝ) * (r.choose b:ℝ) := by
  rw [show n-r=n-b-(r-b) by omega,Nat.choose_symm (by omega : r-b ≤ n-b),mul_comm]
  exact_mod_cast (Nat.choose_mul (n:=n) hb).symm



set_option maxHeartbeats 2000000 in
theorem transfer_profile {n : ℕ} (f : ℕ → ℝ) (w : Fin (n+1) → ℝ)
    (hp : ∀ b : ℕ, b ≤ n → (n.choose b:ℝ) * f b =
      ∑ j,w j * ((-1:ℝ)^b * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b))
    (r : ℕ) (hr : r ≤ n) :
    (∑ b ∈ range (r+1), (-1:ℝ)^b * (r.choose b:ℝ) * f b) =
      ∑ j, w j * (((n-j.val).choose r:ℝ) * ((n-j.val+r).choose r:ℝ) / (n.choose r:ℝ)) := by
  have he (b : ℕ) (hb : b ≤ n) :
      (n.choose b:ℝ) * ((-1:ℝ)^b * f b) =
        ∑ j, w j * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b := by
    rw [mul_left_comm,hp b hb,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_left_comm,← mul_assoc ((-1:ℝ)^b),← mul_pow]
    norm_num
  have hv (j : Fin (n+1)) :
      (∑ b ∈ range (n+1), ((n-b).choose (n-r):ℝ) *
        JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b) =
       ((n-j.val).choose r:ℝ) * ((n-j.val+r).choose r:ℝ) := by
    have hj := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
    have h := spectrum_moment (n-j.val) j.val r (by rw [hj]; exact hr)
    rw [hj] at h
    exact h
  have hc : 0 < (n.choose r:ℝ) := by exact_mod_cast Nat.choose_pos hr
  apply mul_left_cancel₀ hc.ne'
  calc
    _ = ∑ b ∈ range (r+1), ((n-b).choose (n-r):ℝ) *
          ((n.choose b:ℝ) * ((-1:ℝ)^b * f b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [← mul_assoc ((n-b).choose (n-r):ℝ),transfer_factor n r b hr (Nat.le_of_lt_succ (mem_range.mp hb))]
      ring
    _ = ∑ b ∈ range (n+1), ((n-b).choose (n-r):ℝ) *
          ((n.choose b:ℝ) * ((-1:ℝ)^b * f b)) := by
      apply Finset.sum_subset (range_mono (by omega))
      intro b hb hn
      simp only [mem_range] at hb hn
      rw [Nat.choose_eq_zero_of_lt (by omega : n-b < n-r)]
      simp
    _ = ∑ b ∈ range (n+1), ∑ j, w j * (((n-b).choose (n-r):ℝ) *
          JohnsonGenerating.ev j.val (n-j.val) (n-j.val) b) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [he b (Nat.le_of_lt_succ (mem_range.mp hb)),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_left_comm]
    _ = _ := by
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum,hv]
      field_simp

lemma measure_of_zero {n : ℕ} (f : ℕ → ℝ) (w : Fin (n+1) → ℝ)
    (hw : ∑ j,w j=1) (hp : (n.choose 0:ℝ) * f 0 =
      ∑ j,w j * ((-1:ℝ)^0 * JohnsonGenerating.ev j.val (n-j.val) (n-j.val) 0)) :
    f 0=1 := by
  have he (j i : ℕ) : JohnsonGenerating.ev j i i 0=1 := by simp [ev_formula]
  simpa only [he,pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,mul_one,hw] using hp

theorem profile_exists {n d : ℕ} (Ψ : (Fin n → Fin d) → ℂ) :
    ∃ f : ℕ → ℝ, ∀ k a : ℕ, ∀ h : k+a=n,
      f a = (n.choose a : ℝ) * purity (fun g : Fin (k+a) → Fin d => Ψ (g ∘ finCongr h.symm)) := by
  refine ⟨fun a => if h : a ≤ n then (n.choose a : ℝ) * purity
    (fun g : Fin (n-a+a) → Fin d => Ψ (g ∘ finCongr (Nat.sub_add_cancel h).symm)) else 0,?_⟩
  intro k a h
  simp only [dif_pos (by omega : a ≤ n)]
  have hh : k=n-a := by omega
  subst k
  rfl



/- For odd r ≥ 11 the rough estimate 3*r*sqrt(r) is at most r*(r-1).
The sum with dyadic weights telescopes exactly, with room to spare. -/
lemma odd_budget (m : ℕ) :
    (∑ t ∈ range m, ((11+2*t:ℕ) : ℝ) * (10+2*(t:ℝ)) / 2^(11+2*t)) + 9/512 ≤ 1/10 := by
  let G := fun r : ℕ => (36*(r:ℝ)^2+12*(r:ℝ)+56)/(27 * 2^r)
  have step (r : ℕ) : G r = (r:ℝ) * ((r:ℝ)-1) / 2^r + G (r+2) := by
    unfold G
    rw [pow_add]
    push_cast
    field_simp
    ring
  have h (l : ℕ) :
      (∑ t ∈ range l, ((11+2*t:ℕ) : ℝ) * (10+2*(t:ℝ)) / 2^(11+2*t)) +
      G (11+2*l) = G 11 := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,show 11+2*(l+1)=11+2*l+2 by omega,← ih]
      rw [step (11+2*l)]
      push_cast
      ring
  have hg : 0 ≤ G (11+2*m) := by unfold G; positivity
  have h0 : G 11 + 9/512 ≤ 1/10 := by norm_num [G]
  linarith only [hg,h m,h0]

lemma sum_odd_budget (m : ℕ) (X : ℝ) (hx : 0 ≤ X) (V : ℕ → ℝ)
    (h9 : V 9 ≤ 9*X)
    (ho : ∀ t : ℕ, V (11+2*t) ≤ ((11+2*t:ℕ) : ℝ) * (10+2*(t:ℝ)) * X) :
    V 9 / 512 + ∑ t ∈ range m,V (11+2*t)/2^(11+2*t) ≤ X / 10 := by
  have h : (∑ t ∈ range m,V (11+2*t)/2^(11+2*t)) ≤
       (∑ t ∈ range m, ((11+2*t:ℕ) : ℝ) * (10+2*(t:ℝ)) / 2^(11+2*t)) * X := by
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro t _
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (ho t) (by positivity)
  linarith only [h,h9,mul_le_mul_of_nonneg_right (odd_budget m) hx]



lemma adjacent_choose (i r : ℕ) :
    ((i.choose (r+1)):ℝ) * ((r:ℝ)+1) =
    ((i.choose r):ℝ) * ((i:ℝ) - (r:ℝ)) := by
  by_cases hr : r ≤ i
  · have q := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq i r)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hr] using q
  · simp [Nat.choose_eq_zero_of_lt (by omega : i < r),Nat.choose_eq_zero_of_lt (by omega : i < r+1)]

set_option maxHeartbeats 900000 in
lemma step_B {n i : ℕ} (b : ℕ → ℝ)
    (hb : ∀ r, b r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ))
    (r : ℕ) (hr : r < n) :
    ((r:ℝ)+1)*((n:ℝ)-r)*b (r+1) =
    ((i:ℝ)*(i+1) - (r:ℝ)*(r+1))*b r := by
  have h₀ : (n.choose (r+1):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have h₁ : (n.choose r:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr.le).ne'
  have h₂ := adjacent_choose i r
  have h₃ := adjacent_choose n r
  have h₄ : ((i:ℝ)+r+1)*((i+r).choose r:ℝ) =
      ((i+(r+1)).choose (r+1):ℝ)*((r:ℝ)+1) := by
    rw [← Nat.add_assoc]
    exact_mod_cast Nat.add_one_mul_choose_eq (i+r) r
  rw [hb,hb]
  field_simp
  calc
    _ = ((i.choose (r+1):ℝ) * ((r:ℝ)+1)) *
        (((i+(r+1)).choose (r+1):ℝ)*((r:ℝ)+1)) * (n.choose (r+1):ℝ) := by
      linear_combination -((r:ℝ)+1) * (i.choose (r+1):ℝ) *
        ((i+(r+1)).choose (r+1):ℝ) * h₃
    _ = _ := by rw [h₂,← h₄]; ring

lemma base_quadratic {n i : ℕ} (hn : 146 ≤ n) (b : ℕ → ℝ)
    (hb : ∀ r, b r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ)) :
    1 - 49/100 * b 1 + 7/50 * (b 1)^2 ≤ 1 - 97/200 * b 1 + 7/25 * b 2 := by
  have h := step_B b hb 1 (by omega : 1 < n)
  have h₀ := step_B b hb 0 (by omega : 0 < n)
  have hz : b 0=1 := by simp [hb]
  rw [hz] at h₀
  norm_num at h h₀
  have hx : 0 ≤ b 1 := by rw [hb]; positivity
  have hc' : (146:ℝ) ≤ n := by exact_mod_cast hn
  have hy : 0 ≤ ((n:ℝ)-57) * b 1 := mul_nonneg (by linarith) hx
  have hc : 0 < ((n:ℝ)-1) := by linarith
  apply le_of_mul_le_mul_left _ hc
  linarith only [sq_nonneg (b 1), hy, h, congrArg (fun x : ℝ => b 1 * x) h₀]

lemma base_positive {n i : ℕ} (hn : 146 ≤ n) (b : ℕ → ℝ)
    (hb : ∀ r, b r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ)) :
    0 ≤ 1 - 97/200 * b 1 + 7/25 * b 2 := by
  apply le_trans _ (base_quadratic hn b hb)
  linarith only [sq_nonneg (4*b 1-7)]



/- It is enough to pay for nonzero indices divisible by four. -/
lemma middle_of_point {k i : ℕ} (hi : i ≤ k+k) (E : ℝ) (he : 0 ≤ E)
    (h : ∀ r : ℕ, r ≤ k → r+r=i → Even r →
      ((k+r).choose r:ℝ)*(k.choose r:ℝ)/((k+k).choose (r+r):ℝ) ≤ E) :
    (-1:ℝ)^k * JohnsonGenerating.ev (k+k-i) i i k ≤ ((k+k).choose k:ℝ)*E := by
  rcases Nat.even_or_odd i with ⟨r,rfl⟩|⟨r,hr⟩
  · have hc : 0 < (((k+k).choose (r+r)):ℝ) := by exact_mod_cast Nat.choose_pos hi
    have hk : 0 ≤ ((k+k).choose k:ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hc
    rw [central_even k r (by omega)]
    rcases Nat.even_or_odd r with hp|hp
    · have hm := (div_le_iff₀ hc).mp (h r (by omega) rfl hp)
      rw [hp.neg_one_pow]
      linarith only [mul_le_mul_of_nonneg_left hm hk]
    · rw [hp.neg_one_pow]
      have hn : 0 ≤ ((k+k).choose k:ℝ) * ((k+r).choose r:ℝ) * (k.choose r:ℝ) := by positivity
      linarith only [hn, mul_nonneg hc.le (mul_nonneg hk he)]
  · rw [hr,two_mul,central_odd k r (by omega),mul_zero]
    positivity

lemma mean_expansion {n : ℕ} (w : Fin (n+1) → ℝ) (b : Fin (n+1) → ℕ → ℝ)
    (V : ℕ → ℝ) (hw : ∑ j,w j=1) (hv : ∀ r, V r = ∑ j,w j*b j r) :
    (∑ j, w j * (1-97/200*b j 1 + 7/25*b j 2 + b j 7/250 +
      (b j 9/512 + ∑ t ∈ range n,b j (11+2*t)/2^(11+2*t))/5)) =
    1-97/200*V 1 + 7/25*V 2 + V 7/250 +
      (V 9/512 + ∑ t ∈ range n,V (11+2*t)/2^(11+2*t))/5 := by
  have htail : (∑ j,w j * (∑ t ∈ range n,b j (11+2*t)/2^(11+2*t))) =
      ∑ t ∈ range n,V (11+2*t)/2^(11+2*t) := by
    simp_rw [Finset.mul_sum,← mul_div_assoc]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← Finset.sum_div, hv]
  simp only [mul_add,mul_sub,mul_one,← mul_div_assoc,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_div,htail,hw]
  have hscale (d : ℝ) (r : ℕ) : ∑ j,w j*(d*b j r) = d*V r := by
    rw [hv,Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm]
  rw [hscale,hscale,hv 7,hv 9]

lemma average_middle {k : ℕ} (w : Fin (k+k+1) → ℝ) (b : Fin (k+k+1) → ℕ → ℝ)
    (V : ℕ → ℝ) (M : ℝ) (hw : ∑ j,w j=1) (hpos : ∀ j,0 ≤ w j)
    (hv : ∀ r, V r = ∑ j,w j*b j r)
    (hm : ((k+k).choose k:ℝ) * M =
      ∑ j, w j * ((-1:ℝ)^k * JohnsonGenerating.ev j.val (k+k-j.val) (k+k-j.val) k))
    (hp : ∀ j : Fin (k+k+1),
      (-1:ℝ)^k * JohnsonGenerating.ev j.val (k+k-j.val) (k+k-j.val) k ≤
      ((k+k).choose k:ℝ) * (1-97/200*b j 1 + 7/25*b j 2 + b j 7/250 +
        (b j 9/512 + ∑ t ∈ range (k+k),b j (11+2*t)/2^(11+2*t))/5)) :
    M ≤ 1-97/200*V 1 + 7/25*V 2 + V 7/250 +
      (V 9/512 + ∑ t ∈ range (k+k),V (11+2*t)/2^(11+2*t))/5 := by
  have hk : 0 < ((k+k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+k)
  apply le_of_mul_le_mul_left _ hk
  rw [hm,← mean_expansion w b V hw hv,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [mul_left_comm ((k+k).choose k:ℝ)]
  exact mul_le_mul_of_nonneg_left (hp j) (hpos j)



/- Saturate the missing bound for r>n by zero. -/
theorem transfer_estimates {n : ℕ} (hn : 146 ≤ n)
    (V f : ℕ → ℝ) (h0 : f 0=1) (hpos : 0 ≤ V 1)
    (hv : ∀ r, r ≤ n → V r = ∑ b ∈ range (r+1),(-1:ℝ)^b * (r.choose b:ℝ) * f b)
    (hout : ∀ r, n < r → V r=0)
    (hd : 56/125 * (1-f 1) ≤ 1-f 2)
    (ho : ∀ r : ℕ, 7 ≤ r → r ≤ n → Odd r →
       (∑ b ∈ range (r+1),(-1:ℝ)^b * (r.choose b:ℝ) * f b) ≤
        (if r ≤ 9 then (r:ℝ) else (r:ℝ) * (r-1:ℝ)) * (1-f 1)) :
    V 1 = 1-f 1 ∧ V 2 ≤ 194/125 * V 1 ∧ V 7 ≤ 7*V 1 ∧
      V 9/512 + ∑ t ∈ range n,V (11+2*t)/2^(11+2*t) ≤ V 1 / 10 := by
  have h₁ : V 1 = 1-f 1 := by
    rw [hv 1 (by omega)]
    norm_num [sum_range_succ,h0]
    ring
  have h₂ : V 2 = 1-2*f 1+f 2 := by
    rw [hv 2 (by omega)]
    norm_num [sum_range_succ,h0,Nat.choose]
    ring
  have hsmall (r : ℕ) (hr : 7 ≤ r) (hr' : r ≤ 9) (hodd : Odd r) : V r ≤ r*V 1 := by
    have hh := ho r hr (by omega) hodd
    rw [if_pos hr',← hv r (by omega),← h₁] at hh
    exact hh
  refine ⟨h₁,by linarith only [h₁,h₂,hd],?_,?_⟩
  · simpa only [Nat.cast_ofNat] using hsmall 7 (by decide) (by decide) (by decide)
  apply sum_odd_budget n _ hpos V
  · simpa only [Nat.cast_ofNat] using hsmall 9 (by decide) (by decide) (by decide)
  intro t
  by_cases h : 11+2*t ≤ n
  · have hodd : Odd (11+2*t) := ⟨5+t,by omega⟩
    have hh := ho _ (by omega) h hodd
    rw [if_neg (by omega : ¬11+2*t ≤ 9),← hv _ h,← h₁] at hh
    rwa [show 10+2*(t:ℝ)=((11+2*t:ℕ):ℝ)-1 by push_cast; ring]
  · rw [hout _ (by omega)]
    positivity



set_option maxHeartbeats 3000000 in
theorem dense_deficit {k d : ℕ} (hk : 73 ≤ k)
    (Ψ : (Fin (k+k) → Fin d) → ℂ) (ha : Antisymmetric Ψ) (hu : ∑ g, ‖Ψ g‖^2=1)
    (f : ℕ → ℝ) (hf : ∀ p a : ℕ, ∀ h : p+a=k+k,
      f a = ((k+k).choose a : ℝ) * purity (fun g : Fin (p+a) → Fin d => Ψ (g ∘ finCongr h.symm)))
    (hd : 56/125 * (1-f 1) ≤ 1-f 2)
    (ho : ∀ r : ℕ, 7 ≤ r → r ≤ k+k → Odd r →
      (∑ b ∈ range (r+1),(-1:ℝ)^b * (r.choose b:ℝ) * f b) ≤
        (if r ≤ 9 then (r:ℝ) else (r:ℝ) * (r-1:ℝ)) * (1-f 1))
    (hs : ∀ m : ℕ, m ≤ k → Even m →
      let n := k+k
      let i := m+m
      let b := fun r : ℕ => (i.choose r:ℝ)*((i+r).choose r:ℝ)/(n.choose r:ℝ)
      ((k+m).choose m:ℝ)*(k.choose m:ℝ)/(n.choose i:ℝ) ≤
        1-97/200*b 1 + 7/25*b 2 + b 7/250 +
          (b 9/512 + ∑ t ∈ range n,b (11+2*t)/2^(11+2*t))/5) :
    f k ≤ 1 - 61/25000 * (1-f 1) ∧ 0 ≤ 1-f 1 := by
  obtain ⟨w,hw,hn,hp⟩ := all_cuts Ψ ha hu f hf
  let n := k+k
  have hlarge : 146 ≤ n := by unfold n; omega
  let b := fun j : Fin (n+1) => fun r : ℕ =>
    ((n-j.val).choose r:ℝ) * ((n-j.val+r).choose r:ℝ) / (n.choose r:ℝ)
  have hb (j : Fin (n+1)) (r : ℕ) : 0 ≤ b j r := by unfold b; positivity
  let V := fun r : ℕ => ∑ j, w j*b j r
  have hv (r : ℕ) (hr : r ≤ n) : V r =
      ∑ a ∈ range (r+1),(-1:ℝ)^a * (r.choose a:ℝ) * f a :=
    (transfer_profile f w hp r hr).symm
  have hout (r : ℕ) (hr : n < r) : V r=0 := by
    unfold V
    apply sum_eq_zero
    intro j _
    simp only [b,Nat.choose_eq_zero_of_lt hr,Nat.cast_zero,div_zero,mul_zero]
  have hpos : 0 ≤ V 1 := sum_nonneg fun j _ => mul_nonneg (hw j) (hb j 1)
  obtain ⟨h₁,h₂,h₇,ht⟩ := transfer_estimates hlarge V f
    (measure_of_zero f w hn (hp 0 (Nat.zero_le _))) hpos hv hout hd ho
  refine ⟨?_,h₁ ▸ hpos⟩
  rw [← h₁]
  apply combine_deficit _ _ _ _ _ _ h₂ h₇ ht
  apply average_middle w b V _ hn hw (fun _ => rfl) (hp k (by omega))
  intro j
  let i := n-j.val
  change (-1:ℝ)^k * JohnsonGenerating.ev j.val i i k ≤ _
  have hi : i ≤ k+k := Nat.sub_le _ _
  have hrev : k+k-i=j.val := by
    have hj : j.val < n+1 := j.isLt
    dsimp [i,n] at *
    omega
  conv_lhs => rw [← hrev]
  apply middle_of_point hi
  · have hbase := base_positive (i:=i) hlarge (b j) (fun _ => rfl)
    have hp' : 0 ≤ b j 9/512 + ∑ t ∈ range n, b j (11+2*t)/2^(11+2*t) := by
      apply add_nonneg (div_nonneg (hb j 9) (by norm_num))
      apply sum_nonneg
      exact fun t _ => div_nonneg (hb j _) (by positivity)
    exact add_nonneg (add_nonneg hbase (div_nonneg (hb j 7) (by norm_num)))
      (div_nonneg hp' (by norm_num))
  · intro m hm he heven
    have h := hs m hm heven
    dsimp only at h
    rw [he] at h ⊢
    exact h



/- Shift the upper binomial parameter in the transfer coefficient. -/
lemma top_choose (i r : ℕ) :
    (((i+1).choose r):ℝ)*((i:ℝ)+1-r) =
      (i.choose r:ℝ)*((i:ℝ)+1) := by
  by_cases hr : r ≤ i+1
  · have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_mul_succ_eq i r).symm
    simpa only [Nat.cast_mul,Nat.cast_sub hr,Nat.cast_add,Nat.cast_one] using h
  · simp [Nat.choose_eq_zero_of_lt (by omega : i < r),Nat.choose_eq_zero_of_lt (by omega : i+1 < r)]

lemma next_choose (i r : ℕ) :
    (((i+1).choose (r+1)):ℝ)*((r:ℝ)+1) = ((i:ℝ)+1)*(i.choose r:ℝ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq i r).symm

lemma rising_choose (i r : ℕ) :
    (((i+r+1).choose r):ℝ)*((i:ℝ)+1) = ((i:ℝ)+r+1)*((i+r).choose r:ℝ) := by
  have ht := top_choose (i+r) r
  push_cast at ht
  rw [show (i:ℝ)+r+1-r=i+1 by ring,mul_comm (((i+r).choose r):ℝ)] at ht
  exact ht

lemma upper_shift (i r : ℕ) :
    ((r:ℝ)+1)^2 * (((i+2).choose (r+1)):ℝ) * (((i+2+(r+1)).choose (r+1)):ℝ) =
    ((i:ℝ)+r+3)*(i+r+2)*(((i+1).choose r):ℝ)*(((i+1+r).choose r):ℝ) := by
  have h₁ := next_choose (i+1) r
  have h₂ := next_choose (i+1+r+1) r
  have h₃ := rising_choose (i+1) r
  rw [show i+1+r+1+1=i+2+(r+1) by omega] at h₂
  push_cast at h₁ h₂ h₃
  calc
    _ = (((i+1+1).choose (r+1)):ℝ)*((r:ℝ)+1) *
        ((((i+2+(r+1)).choose (r+1)):ℝ)*((r:ℝ)+1)) := by ring
    _ = _ := by
      rw [h₁,h₂]
      linear_combination ((i:ℝ)+1+r+1+1) * (((i+1).choose r):ℝ) * h₃

lemma lower_shift (i r : ℕ) :
    ((r:ℝ)+1)^2 * ((i.choose (r+1)):ℝ) * (((i+(r+1)).choose (r+1)):ℝ) =
    ((i:ℝ)-r)*(i+1-r)*(((i+1).choose r):ℝ)*(((i+1+r).choose r):ℝ) := by
  have h₁ := adjacent_choose i r
  have h₂ := adjacent_choose (i+1+r) r
  have h₃ := top_choose i r
  push_cast at h₂
  rw [show i+(r+1)=i+1+r by omega]
  calc
    _ = (i.choose (r+1):ℝ)*((r:ℝ)+1) *
        ((((i+1+r).choose (r+1)):ℝ)*((r:ℝ)+1)) := by ring
    _ = _ := by
      rw [h₁,h₂]
      linear_combination -((i:ℝ)-r)*(((i+1+r).choose r):ℝ) * h₃

lemma up_step {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i j r : ℕ) (hr : r < n) (v : ℝ)
    (h : ((r:ℝ)+1)^2 * ((i.choose (r+1)):ℝ) * (((i+(r+1)).choose (r+1)):ℝ) =
         v*(j.choose r:ℝ)*((j+r).choose r:ℝ)) :
    2*((r:ℝ)+1)*(n-r:ℝ)*u i (r+1) = v*u j r := by
  have h₀ : (n.choose (r+1):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  have h₁ : (n.choose r:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr.le).ne'
  have h₂ := adjacent_choose n r
  rw [hu,hu,pow_succ]
  field_simp
  linear_combination
    - ((r:ℝ)+1) * (i.choose (r+1):ℝ) * (((i+(r+1)).choose (r+1)):ℝ) * h₂ +
    (n.choose (r+1):ℝ) * h



lemma same_step {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i r : ℕ) (hr : r < n) :
    2*((r:ℝ)+1)*(n-r:ℝ)*u i (r+1) =
    ((i:ℝ)*(i+1) - (r:ℝ)*(r+1))*u i r := by
  have h := step_B (n:=n) (i:=i)
    (fun r => (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ)) (fun _ => rfl) r hr
  rw [hu,hu,pow_succ]
  rw [← mul_div_assoc,← mul_div_assoc ((i:ℝ)*(i+1) - (r:ℝ)*(r+1))]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  linear_combination (2 * 2^r) * h

set_option maxHeartbeats 1400000 in
lemma shift_telescope {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i r : ℕ) (hr : r < n) :
    ((n:ℝ)-i-1)*u (i+2) (r+1) - ((n:ℝ)+i+2)*u i (r+1) =
      (2*(i:ℝ)+3)*(u (i+1) r - u (i+1) (r+1)) := by
  have h₁ := up_step u hu _ _ _ hr _ (upper_shift i r)
  have h₂ := up_step u hu _ _ _ hr _ (lower_shift i r)
  have h₃ := same_step u hu (i+1) r hr
  have hd : (0:ℝ) < n-r := by exact sub_pos.mpr (by exact_mod_cast hr)
  apply mul_left_cancel₀ (show 2*((r:ℝ)+1)*(n-r:ℝ) ≠ 0 by positivity)
  push_cast at h₃
  linear_combination ((n:ℝ)-i-1)*h₁ - ((n:ℝ)+i+2)*h₂ + (2*(i:ℝ)+3)*h₃

lemma total_step {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i : ℕ) (hi : i+2 ≤ n) :
    ((n:ℝ)-i-1)*(∑ r ∈ range (n+1),u (i+2) r) =
    ((n:ℝ)+i+2)*(∑ r ∈ range (n+1),u i r) := by
  have h : ∑ r ∈ range n, (((n:ℝ)-i-1)*u (i+2) (r+1) - ((n:ℝ)+i+2)*u i (r+1)) =
      ∑ r ∈ range n, (2*(i:ℝ)+3)*(u (i+1) r - u (i+1) (r+1)) := by
    exact sum_congr rfl (fun r hr => shift_telescope u hu i r (mem_range.mp hr))
  have h0 (j : ℕ) : u j 0=1 := by simp [hu]
  have hz : u (i+1) n=0 := by simp [hu,Nat.choose_eq_zero_of_lt (by omega : i+1<n)]
  have hh : (∑ r ∈ range n,(u (i+1) r - u (i+1) (r+1))) = 1 := by
    rw [← neg_inj,← Finset.sum_neg_distrib]
    simp only [neg_sub]
    rw [Finset.sum_range_sub,h0,hz]
    ring
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,hh] at h
  rw [Finset.sum_range_succ',Finset.sum_range_succ',h0,h0]
  linear_combination h



lemma centre_step (r : ℕ) :
    (((r+r+2).choose (r+1):ℝ) / 2^(r+r+2)) * ((r:ℝ)+r+2) =
    (((r+r).choose r:ℝ) / 2^(r+r)) * ((r:ℝ)+r+1) := by
  have h₁ := next_choose (r+r+1) r
  have h₂ := rising_choose r r
  push_cast at h₁ h₂
  rw [pow_add]
  field_simp
  apply mul_left_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
  linear_combination 2*((r:ℝ)+1)*h₁ + 4*((r:ℝ)+1)*h₂

lemma centre_num (k r : ℕ) :
    ((r:ℝ)+r+2)^2 * (((k+(r+1)).choose (r+1):ℝ) * (k.choose (r+1):ℝ)) =
    ((k:ℝ)+k-(r+r)) * (k+k+(r+r)+2) * (((k+r).choose r:ℝ) * (k.choose r:ℝ)) := by
  have h₁ := next_choose (k+r) r
  have h₂ := adjacent_choose k r
  push_cast at h₁
  rw [← Nat.add_assoc k r 1]
  linear_combination
    4*((r:ℝ)+1)*(k.choose (r+1):ℝ) * h₁ +
    4*((k:ℝ)+r+1)*((k+r).choose r:ℝ) * h₂

lemma centre_denom (n i : ℕ) :
    ((n.choose (i+2)):ℝ)*((i:ℝ)+2)*(i+1) =
    (n.choose i:ℝ)*(n-i:ℝ)*(n-i-1:ℝ) := by
  have h₁ := adjacent_choose n (i+1)
  have h₂ := adjacent_choose n i
  push_cast at h₁
  linear_combination ((i:ℝ)+1)*h₁ + ((n:ℝ)-i-1)*h₂

set_option maxHeartbeats 1600000 in
lemma centre_sum {k : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / ((k+k).choose r:ℝ) / 2^r)
    (m : ℕ) (hm : m ≤ k) :
    ((k+m).choose m:ℝ)*(k.choose m:ℝ) =
      ((k+k).choose (m+m):ℝ) * (((m+m).choose m:ℝ) / 2^(m+m)) *
        (∑ r ∈ range (k+k+1),u (m+m) r) := by
  induction m with
  | zero =>
    have hz : (∑ r ∈ range (k+k+1),u 0 r) = 1 := by
      rw [sum_range_succ']
      have h (r : ℕ) : u 0 (r+1) = 0 := by simp [hu,Nat.choose_eq_zero_of_lt]
      simp only [h,sum_const_zero,zero_add]
      simp [hu]
    simp [hz]
  | succ m ih =>
    have he := total_step u hu (m+m) (by omega)
    have hd := centre_denom (k+k) (m+m)
    have hc := centre_step m
    push_cast at he hd
    rw [show m.succ+m.succ=m+m+2 by omega]
    apply mul_left_cancel₀ (show ((m:ℝ)+m+2)^2 ≠ 0 by positivity)
    rw [centre_num k m,ih (by omega)]
    let A : ℝ := ((k+k).choose (m+m):ℝ)
    let B : ℝ := ((k+k).choose (m+m+2):ℝ)
    let c : ℝ := (((m+m).choose m:ℝ) / 2^(m+m))
    let q : ℝ := ∑ r ∈ range (k+k+1),u (m+m+2) r
    linear_combination
      - ((k:ℝ)+k-(m+m))*A*c * he - c*q * hd - ((m:ℝ)+m+2)*B*q * hc



lemma compare_three (p q s t x y z : ℝ) (hp : 0 < p) (ht : 0 < t)
    (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h₁ : p*y=q*x) (h₂ : s*z=t*y) (h₃ : 16*q*s ≤ 27*p*t) :
    y ≤ 13/20 * (x+z) := by
  have hy : 16*y^2 ≤ 27*x*z := by
    apply le_of_mul_le_mul_left _ (mul_pos hp ht)
    calc
      _ = 16*q*s*(x*z) := by
        linear_combination 16*t*y * h₁ - 16*q*x * h₂
      _ ≤ 27*p*t*(x*z) := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hx hz)
      _ = _ := by ring
  by_contra! h
  have hsq : (13/20 * (x+z))^2 < y^2 := by
    exact pow_lt_pow_left₀ h (by positivity) (by decide)
  linarith only [hy,hsq,sq_nonneg (x-z),mul_nonneg hx hz]

set_option maxHeartbeats 1800000 in
lemma pair_bound {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i : ℕ) (hi : i ≤ n) (he : Even i) (j : ℕ) :
    u i (8+2*j) ≤ u i (7+2*j) + 13/20 * u i (9+2*j) := by
  let a := 7+2*j
  have hp (r : ℕ) : 0 ≤ u i r := by rw [hu]; positivity
  rw [show 8+2*j = a+1 by unfold a; omega,show 9+2*j=a+1+1 by unfold a; omega]
  by_cases h : a+1 ≤ i
  · have h₁ := same_step u hu i a (by omega)
    by_cases h' : i=a+1
    · have hle : u i (a+1) ≤ u i a := by
        have heq : ((n:ℝ)-a)*u i (a+1) = u i a := by
          have hit : (i:ℝ)=a+1 := by exact_mod_cast h'
          rw [hit] at h₁
          apply mul_left_cancel₀ (show 2*((a:ℝ)+1) ≠ 0 by positivity)
          linear_combination h₁
        have hna : (a:ℝ)+1 ≤ n := by exact_mod_cast h.trans hi
        linarith only [heq,mul_le_mul_of_nonneg_right hna (hp (a+1))]
      exact hle.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (hp _)))
    obtain ⟨l,hl⟩ := he
    have hi' : a+1+2 ≤ i := by unfold a at *; omega
    have h₂ := same_step u hu i (a+1) (by omega)
    push_cast at h₂
    have hia : (a:ℝ)+1+2 ≤ i := by exact_mod_cast hi'
    have han : (a:ℝ)+1+2 ≤ n := by exact_mod_cast hi'.trans hi
    have ha : (7:ℝ) ≤ a := by exact_mod_cast (by unfold a; omega : 7 ≤ a)
    have hq : 0 < (i:ℝ)-a-1 := by linarith
    rw [show (i:ℝ)*(i+1)-a*(a+1) = (i-a)*(i+a+1) by ring] at h₁
    rw [show (i:ℝ)*(i+1)-(a+1)*(a+1+1) = (i-a-1)*(i+a+2) by ring] at h₂
    have hn : 0 < (n:ℝ)-a := by linarith
    have hn' : 0 ≤ (n:ℝ)-(a+1) := by linarith
    refine le_trans (compare_three _ _ _ _ _ _ _ (by positivity) (by positivity)
      (hp a) (hp _) h₁ h₂ ?_) ?_
    · have h₃ : 2*((i:ℝ)-a) ≤ 3*(i-a-1) := by linarith
      have h₄ : 8*((a:ℝ)+1+1) ≤ 9*(a+1) := by linarith
      have h₅ : (i:ℝ)+a+1 ≤ i+a+2 := by linarith
      have h₆ : (n:ℝ)-(a+1) ≤ n-a := by linarith
      have hg := mul_le_mul (mul_le_mul h₃ h₄ (by positivity) (by positivity))
        (mul_le_mul h₅ h₆ hn' (by positivity)) (by positivity) (by positivity)
      linear_combination 2 * hg
    · linarith only [hp a]
  · rw [hu i (a+1),Nat.choose_eq_zero_of_lt (by omega : i<a+1)]
    simpa only [Nat.cast_zero,zero_mul,zero_div] using
      (show 0 ≤ u i a + 13/20 * u i (a+1+1) from
        add_nonneg (hp _) (mul_nonneg (by norm_num) (hp _)))



lemma split_pairs (f : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range (2*m),f (7+j)) = ∑ j ∈ range m,(f (7+2*j) + f (8+2*j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, sum_range_succ,sum_range_succ,ih,sum_range_succ]
    rw [show 7+(2*m+1)=8+2*m by omega]
    ring

lemma add_front (f : ℕ → ℝ) (hp : ∀ t, 0 ≤ f t) (m a : ℕ) :
    (∑ t ∈ range m, f (a+2*t)) ≤ f a + ∑ t ∈ range m, f (a+2+2*t) := by
  have he : ∑ t ∈ range (m+1), f (a+2*t) = f a + ∑ t ∈ range m, f (a+2+2*t) := by
    rw [sum_range_succ',Nat.mul_zero,Nat.add_zero,add_comm]
    congr 1
    apply sum_congr rfl
    intro t _
    rw [show a+2*(t+1)=a+2+2*t by omega]
  rw [← he,sum_range_succ]
  exact le_add_of_nonneg_right (hp _)

lemma tail_bound {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i : ℕ) (hi : i ≤ n) (he : Even i) :
    73/1000 * (∑ j ∈ range (n+1), u i j) ≤
    73/1000 * (∑ j ∈ range 7, u i j) + 162/1000 * u i 7 +
      (u i 9 + ∑ t ∈ range n, u i (11+2*t))/5 := by
  have hp (r : ℕ) : 0 ≤ u i r := by rw [hu]; positivity
  have hsum : (∑ j ∈ range (n+1), u i j) = ∑ j ∈ range (7+2*n),u i j := by
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    simp only [mem_range] at hj
    rw [hu,Nat.choose_eq_zero_of_lt (by omega : i < j)]
    simp
  have hadd := sum_le_sum (s:=range n) (fun j _ => pair_bound u hu i hi he j)
  rw [sum_add_distrib,← mul_sum] at hadd
  have h7 := add_front (u i) hp n 7
  have h9 := add_front (u i) hp n 9
  have htail : 0 ≤ ∑ t ∈ range n,u i (11+2*t) := sum_nonneg (fun _ _ => hp _)
  rw [hsum,sum_range_add,split_pairs,sum_add_distrib]
  linarith only [hadd,h7,h9,hp 7,hp 9,htail]



set_option maxHeartbeats 1000000 in
lemma seed_upper {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (hn : 146 ≤ n) (i : ℕ) (x : ℝ) (hx : 0 ≤ x) (hxi : n*x=(i:ℝ)*(i+1))
    (r : ℕ) (hr : r ≤ 6) :
    u i r ≤ (13/25*x)^r / (r.factorial:ℝ) := by
  induction r with
  | zero => simp [hu]
  | succ r ih =>
    have h := same_step u hu i r (by omega)
    have hn' : (146:ℝ) ≤ n := by exact_mod_cast hn
    have hr' : (r:ℝ) ≤ 5 := by exact_mod_cast (by omega : r ≤ 5)
    have hp : 0 ≤ u i r := by rw [hu]; positivity
    have hv : (i:ℝ)*(i+1) - (r:ℝ)*(r+1) ≤ 2*(n-r:ℝ)*(13/25*x) := by
      have hi : 0 ≤ ((n:ℝ)-26*r) * x := mul_nonneg (by linarith) hx
      linarith only [hi,hxi,show 0 ≤ (r:ℝ)*(r+1) by positivity]
    have hd : 0 < (n-r:ℝ) := by linarith
    apply le_of_mul_le_mul_left _ (show 0 < 2*((r:ℝ)+1)*(n-r:ℝ) by positivity)
    rw [h,Nat.factorial_succ,pow_succ]
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_right hv hp) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)) ?_
    exact le_of_eq (by field_simp)

set_option maxHeartbeats 1000000 in
lemma seed_lower {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (hn : 146 ≤ n) (i : ℕ) (hi : 120 ≤ i) (x : ℝ) (hx : 0 ≤ x) (hxi : n*x=(i:ℝ)*(i+1))
    (r : ℕ) (hr : r ≤ 7) :
    (49/100*x)^r / (r.factorial:ℝ) ≤ u i r := by
  induction r with
  | zero => simp [hu]
  | succ r ih =>
    have h := same_step u hu i r (by omega)
    have hn' : (146:ℝ) ≤ n := by exact_mod_cast hn
    have hr' : (r:ℝ) ≤ 6 := by exact_mod_cast (by omega : r ≤ 6)
    have hi' : (120:ℝ) ≤ i := by exact_mod_cast hi
    have hp : 0 ≤ u i r := by rw [hu]; positivity
    have hv : 2*(n-r:ℝ)*(49/100*x) ≤ (i:ℝ)*(i+1) - (r:ℝ)*(r+1) := by
      have hb : 120*121 ≤ (i:ℝ)*(i+1) := mul_le_mul hi' (by linarith) (by norm_num) (by positivity)
      have hs : (r:ℝ)*(r+1) ≤ 6*7 := mul_le_mul hr' (by linarith) (by positivity) (by norm_num)
      linarith only [hb,hs,hxi,show 0 ≤ (r:ℝ)*x by positivity]
    have hd : 0 < (n-r:ℝ) := by linarith
    apply le_of_mul_le_mul_left _ (show 0 < 2*((r:ℝ)+1)*(n-r:ℝ) by positivity)
    rw [h,Nat.factorial_succ,pow_succ]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hp)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
    exact le_of_eq (by field_simp)



/- On the left use the homogeneous expansion in x and 10-x. On
the right all Taylor coefficients at 10 have the required sign. -/
set_option maxHeartbeats 2400000 in
lemma seed_polynomial (x : ℝ) (hx : 0 ≤ x) :
    73/1000 * (∑ j ∈ range 7, (13/25*x)^j / (j.factorial:ℝ)) ≤
      1 - 49/100*x + 7/50*x^2 + 7/20 * ((49/100*x)^7 / ((7:ℕ).factorial:ℝ)) := by
  norm_num [sum_range_succ,Nat.factorial]
  apply sub_nonneg.mp
  rcases le_total x 10 with h|h
  · have hp : 0 ≤ 10-x := sub_nonneg.mpr h
    exact le_of_le_of_eq (show 0 ≤
      (3685114014613/720000000000:ℝ) * ((10-x)/10)^0 * (x/10)^7 +
      (13873705217/703125000:ℝ) * ((10-x)/10)^1 * (x/10)^6 +
      (2397855869/46875000:ℝ) * ((10-x)/10)^2 * (x/10)^5 +
      (89843489/1875000:ℝ) * ((10-x)/10)^3 * (x/10)^4 +
      (6227051/375000:ℝ) * ((10-x)/10)^4 * (x/10)^3 +
      (20061/25000:ℝ) * ((10-x)/10)^5 * (x/10)^2 +
      (6047/5000:ℝ) * ((10-x)/10)^6 * (x/10)^1 +
      (927/1000:ℝ) * ((10-x)/10)^7 * (x/10)^0 by positivity) (by ring)
  · have hp : 0 ≤ x-10 := sub_nonneg.mpr h
    exact le_of_le_of_eq (show 0 ≤
      (3685114014613/720000000000:ℝ) * (x-10)^0 +
      (11589123960083/7200000000000:ℝ) * (x-10)^1 +
      (1931894373431/4800000000000:ℝ) * (x-10)^2 +
      (13106861868307/144000000000000:ℝ) * (x-10)^3 +
      (17422501592339/1440000000000000:ℝ) * (x-10)^4 +
      (20296200652051/24000000000000000:ℝ) * (x-10)^5 +
      (22294553044243/720000000000000000:ℝ) * (x-10)^6 +
      (678223072849/1440000000000000000:ℝ) * (x-10)^7 by positivity) (by ring)



set_option maxRecDepth 3000 in
lemma central_120 : 1000 * (120:ℕ).choose 60 ≤ 73 * 2^120 := by
  have h := Nat.choose_mul_factorial_mul_factorial (show 60 ≤ 120 by decide)
  have hp : 0 < (60:ℕ).factorial * (120-60:ℕ).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.le_of_mul_le_mul_right _ hp
  rw [mul_assoc,← mul_assoc (Nat.choose 120 60),h]
  decide +kernel

lemma central_large (m : ℕ) (hm : 60 ≤ m) :
    (((m+m).choose m:ℝ) / 2^(m+m)) ≤ 73/1000 := by
  induction m,hm using Nat.le_induction with
  | base =>
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    rw [mul_comm _ (1000:ℝ)]
    exact_mod_cast central_120
  | succ r _ ih =>
    rw [show r.succ+r.succ=r+r+2 by omega]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < (r:ℝ)+r+2 by positivity)
    rw [centre_step]
    exact mul_le_mul ih (by linarith) (by positivity) (by norm_num)

set_option maxHeartbeats 1800000 in
theorem large_certificate (k : ℕ) (hk : 73 ≤ k) (m : ℕ) (hm : m ≤ k) (h60 : 60 ≤ m) :
    let n := k+k
    let i := m+m
    let b := fun r : ℕ => (i.choose r:ℝ)*((i+r).choose r:ℝ)/(n.choose r:ℝ)
    ((k+m).choose m:ℝ)*(k.choose m:ℝ)/(n.choose i:ℝ) ≤
      1-97/200*b 1 + 7/25*b 2 + b 7/250 +
        (b 9/512 + ∑ t ∈ range n,b (11+2*t)/2^(11+2*t))/5 := by
  intro n i b
  let u := fun j r : ℕ => (j.choose r:ℝ) * ((j+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r
  have hi : i ≤ n := by unfold n i; omega
  have hi' : 120 ≤ i := by unfold i; omega
  have hn : 146 ≤ n := by unfold n; omega
  have hx : 0 ≤ b 1 := by unfold b; positivity
  have hxi : (n:ℝ)*b 1=(i:ℝ)*(i+1) := by
    have hd : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [b,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    field_simp
  have hp : 0 ≤ (∑ r ∈ range (n+1),u i r) := by
    apply sum_nonneg
    intro r _
    unfold u
    positivity
  have hct : 0 < (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hm0 : ((k+m).choose m:ℝ)*(k.choose m:ℝ)/(n.choose i:ℝ) =
      ((i.choose m:ℝ)/2^i)*(∑ r ∈ range (n+1),u i r) := by
    apply (div_eq_iff hct.ne').mpr
    rw [centre_sum (k:=k) u (fun _ _ => rfl) m hm]
    unfold n i
    ring
  have hs : (∑ r ∈ range 7,u i r) ≤ ∑ j ∈ range 7, (13/25*b 1)^j / (j.factorial:ℝ) :=
    sum_le_sum (fun j hj => seed_upper u (fun _ _ => rfl) hn i (b 1) hx hxi j
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  have h7 := seed_lower u (fun _ _ => rfl) hn i hi' (b 1) hx hxi 7 le_rfl
  have ht := tail_bound u (fun _ _ => rfl) i hi ⟨m,rfl⟩
  have hb := base_quadratic (i:=i) hn b (fun _ => rfl)
  have hpol := seed_polynomial (b 1) hx
  have he7 : u i 7 = b 7 / 128 := by change b 7 / 2^7 = _; norm_num
  have he9 : u i 9 = b 9 / 512 := by change b 9 / 2^9 = _; norm_num
  have hu : (∑ t ∈ range n,u i (11+2*t)) =
      ∑ t ∈ range n,b (11+2*t)/2^(11+2*t) := rfl
  rw [hm0]
  refine le_trans (mul_le_mul_of_nonneg_right (central_large m h60) hp) ?_
  linarith only [hs,h7,ht,hb,hpol,he7,he9,hu]



/- Small indices. A list stores the coefficients of a polynomial in
n-146 in ascending order. The accumulator in the inner fold is exactly
the carry from the preceding coefficient after multiplication by a
linear polynomial. All checks below are by kernel reduction. -/
lemma list_mul (x : ℝ) (d e : ℤ) (p : List ℤ) (c : ℤ) :
    let ev := fun q : List ℤ => q.foldr (fun (z : ℤ) (r : ℝ) => (z:ℝ)+x*r) 0
    ev (p.foldr (fun a (g : ℤ → List ℤ) v => (v+d*a)::g (e*a)) (fun v => [v]) c) =
      (c:ℝ) + ((d:ℝ)+(e:ℝ)*x)*ev p := by
  intro ev
  unfold ev
  induction p generalizing c with
  | nil => simp
  | cons a q ih =>
    simp only [List.foldr_cons]
    rw [ih (e*a)]
    push_cast
    ring

lemma list_positive (x : ℝ) (hx : 0 ≤ x) (p : List ℤ)
    (h : p.all (fun z => decide (0 ≤ z)) = true) :
    0 ≤ p.foldr (fun (z : ℤ) (r : ℝ) => (z:ℝ)+x*r) 0 := by
  induction p with
  | nil => simp
  | cons a q ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.foldr_cons]
    exact add_nonneg (by exact_mod_cast h.1) (mul_nonneg hx (ih h.2))

lemma transfer_numerator {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i : ℕ) (hi : i ≤ n) (r : ℕ) (hr : r ≤ i) :
    2^r * (r.factorial:ℝ) * (n.descFactorial r:ℝ) * u i r =
       ((i+r).descFactorial (r+r):ℝ) := by
  induction r with
  | zero => simp [hu]
  | succ r ih =>
    have hp := same_step u hu i r (by omega)
    rw [show r.succ+r.succ=r+r+1+1 by omega, show i+r.succ=i+r+1 by omega,
        Nat.succ_descFactorial_succ,Nat.descFactorial_succ (i+r),Nat.descFactorial_succ n,
        Nat.factorial_succ,pow_succ]
    simp only [Nat.cast_mul,Nat.cast_sub (by omega : r+r ≤ i+r),
      Nat.cast_sub (by omega : r ≤ n),Nat.cast_add,Nat.cast_one]
    rw [← ih (by omega)]
    linear_combination (2^r*(r.factorial:ℝ)*(n.descFactorial r:ℝ)) * hp



set_option maxHeartbeats 1800000 in
lemma horner_sound {n : ℕ} (u : ℕ → ℕ → ℝ)
    (hu : ∀ i r, u i r = (i.choose r:ℝ) * ((i+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r)
    (i : ℕ) (hi : i ≤ n) (hn : 146 ≤ n) (a : ℕ → ℤ)
    (step : List ℤ → ℕ → List ℤ)
    (hstep : ∀ (p : List ℤ) (r : ℕ), step p r =
      p.foldr (fun z (g : ℤ → List ℤ) v =>
          (v + (2*(r:ℤ)) * (147-r:ℤ)*z) :: g (2*(r:ℤ)*z))
        (fun v => [v]) (a r * ((i+r).descFactorial (r+r):ℤ)))
    (hpass : ((List.range (i+1)).foldl step []).all (fun z => decide (0 ≤ z)) = true) :
    0 ≤ ∑ r ∈ range (i+1),(a r:ℝ)*u i r := by
  let x : ℝ := n - 146
  let ev := fun p : List ℤ => p.foldr (fun (z : ℤ) (v : ℝ) => (z:ℝ)+x*v) 0
  let P := fun r : ℕ => (List.range (r+1)).foldl step []
  let D := fun r : ℕ => (2:ℝ)^r * (r.factorial:ℝ) * (n.descFactorial r:ℝ)
  have hc (r : ℕ) (hr : r ≤ i) :
      ((a r * ((i+r).descFactorial (r+r):ℤ):ℤ):ℝ) = D r * ((a r:ℝ)*u i r) := by
    push_cast
    rw [← transfer_numerator u hu i hi r hr]
    unfold D
    ring
  have hs (r : ℕ) (hr : r ≤ i) :
      ev (P r) = D r * (∑ j ∈ range (r+1),(a j:ℝ)*u i j) := by
    induction r with
    | zero =>
      rw [sum_range_succ,sum_range_zero,zero_add,← hc _ hr]
      simp [P,List.range_succ,hstep,ev]
    | succ r ih =>
      have hp : P (r+1) = step (P r) (r+1) := by
        unfold P
        rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
      have hd : (((2*((r+1:ℕ):ℤ)) * (147-((r+1:ℕ):ℤ)):ℤ):ℝ) +
          ((2*((r+1:ℕ):ℤ):ℤ):ℝ)*x = 2*((r:ℝ)+1)*(n-r:ℝ) := by
        unfold x
        push_cast
        ring
      have hd' : 2*((r:ℝ)+1)*(n-r:ℝ)*D r = D (r+1) := by
        unfold D
        rw [Nat.factorial_succ,Nat.descFactorial_succ,pow_succ]
        simp only [Nat.cast_mul,Nat.cast_sub (by omega : r ≤ n),Nat.cast_add,Nat.cast_one]
        ring
      have hmul := list_mul x (2*((r+1:ℕ):ℤ) * (147-((r+1:ℕ):ℤ)))
        (2*((r+1:ℕ):ℤ)) (P r) (a (r+1) * ((i+(r+1)).descFactorial (r+1+(r+1)):ℤ))
      dsimp only at hmul
      rw [hp,hstep]
      have ih' := ih (by omega)
      unfold ev at ih' ⊢
      rw [hmul,hd,hc _ hr,ih',← mul_assoc (2*((r:ℝ)+1)*(n-r:ℝ)),hd',sum_range_succ (n:=r+1)]
      ring
  have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast hn)
  have hp : 0 ≤ ev (P i) := list_positive x hx _ hpass
  rw [hs i le_rfl] at hp
  have hd : 0 < D i := by
    have hdi : 0 < n.descFactorial i := Nat.descFactorial_pos.mpr hi
    unfold D
    positivity
  exact nonneg_of_mul_nonneg_right hp hd



set_option maxHeartbeats 1000000 in
lemma charge_identity (n i : ℕ) (hi : i ≤ n) (v : ℕ → ℝ) (hz : ∀ r, i < r → v r=0)
    (c : ℕ → ℤ) (hc : c = fun r : ℕ => if r=0 then (1000:ℤ) else if r=1 then -970
      else if r=2 then 1120 else if r=7 then 512 else if 9 ≤ r ∧ r%2=1 then 200 else 0) :
    (∑ r ∈ range (i+1),(c r:ℝ)*v r) =
      1000*v 0 - 970*v 1 + 1120*v 2 + 512*v 7 +
        200*(v 9 + ∑ t ∈ range n,v (11+2*t)) := by
  have low : (∑ r ∈ range 9,(c r:ℝ)*v r) =
      1000*v 0 - 970*v 1 + 1120*v 2 + 512*v 7 := by
    norm_num [sum_range_succ,hc]
    ring
  have ext : (∑ r ∈ range (i+1),(c r:ℝ)*v r) =
      ∑ r ∈ range (9+2*(n+1)),(c r:ℝ)*v r := by
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range] at hr
    rw [hz r (by omega), mul_zero]
  have high (m : ℕ) :
      (∑ j ∈ range (2*m),(c (9+j):ℝ)*v (9+j)) =
        200*(∑ t ∈ range m,v (9+2*t)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h₁ : c (9+2*m) = 200 := by rw [hc]; dsimp only; split_ifs <;> omega
      have h₂ : c (9+(2*m+1)) = 0 := by
        have hp (r : ℕ) (hr : 9 < r) (he : r%2=0) : c r=0 := by
          simp only [hc,if_neg (by omega : r≠0),if_neg (by omega : r≠1),
            if_neg (by omega : r≠2),if_neg (by omega : r≠7),he]
          norm_num
        exact hp _ (by omega) (by omega)
      rw [show 2*(m+1)=2*m+1+1 by omega,sum_range_succ,sum_range_succ,ih,h₁,h₂,
        sum_range_succ (n:=m)]
      push_cast
      ring
  rw [ext,sum_range_add,low,high,sum_range_succ',Nat.mul_zero,Nat.add_zero,add_comm _ (v 9)]
  have he : (∑ t ∈ range n,v (9+2*(t+1))) = ∑ t ∈ range n,v (11+2*t) := by
    apply sum_congr rfl
    intro t _
    rw [show 9+2*(t+1)=11+2*t by omega]
  rw [he]


set_option maxRecDepth 12000 in
set_option maxHeartbeats 18000000 in
lemma finite_tests :
    let charge := fun r : ℕ => if r=0 then (1000:ℤ) else if r=1 then -970
      else if r=2 then 1120 else if r=7 then 512 else if 9 ≤ r ∧ r%2=1 then 200 else 0
    let num := fun i : ℕ => i.factorial / ((i/2).factorial * (i-i/2).factorial)
    let c := fun (i r : ℕ) => (2^i * charge r - 1000*(num i:ℤ)) *
        ((i+r).descFactorial (r+r):ℤ)
    let step := fun (i : ℕ) (p : List ℤ) (r : ℕ) =>
      p.foldr (fun a (g : ℤ → List ℤ) v =>
          (v + (2*(r:ℤ)) * (147-r:ℤ)*a) :: g (2*(r:ℤ)*a))
        (fun v => [v]) (c i r)
    let check := fun i : ℕ =>
      ((List.range (i+1)).foldl (step i) []).all (fun z => decide (0 ≤ z))
    (List.range 30).all (fun j => check (4*j)) = true := by decide +kernel

set_option maxHeartbeats 1500000 in
lemma charge_compare (n i m : ℕ) (hi : i ≤ n) (v : ℕ → ℝ) (hz : ∀ r, i < r → v r=0)
    (h0 : v 0=1) (c : ℕ → ℤ) (hc : c = fun r : ℕ => if r=0 then (1000:ℤ) else if r=1 then -970
      else if r=2 then 1120 else if r=7 then 512 else if 9 ≤ r ∧ r%2=1 then 200 else 0)
    (h : 0 ≤ ∑ r ∈ range (i+1),((2^i*c r - 1000*(i.choose m:ℤ):ℤ):ℝ)*v r) :
    ((i.choose m:ℝ) / 2^i) * (∑ r ∈ range (n+1),v r) ≤
      1-97/200*(v 1*2) + 7/25*(v 2*4) + (v 7*128)/250 +
        (v 9 + ∑ t ∈ range n,v (11+2*t))/5 := by
  have ext : (∑ r ∈ range (i+1),v r) = ∑ r ∈ range (n+1),v r := by
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    exact hz r (by simp only [mem_range] at hr; omega)
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat,
    sub_mul,mul_assoc,sum_sub_distrib,← mul_sum] at h
  rw [charge_identity n i hi v hz c hc,ext,h0] at h
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity)).mpr
  linear_combination h/1000

set_option maxHeartbeats 2200000 in
theorem small_certificate (k : ℕ) (hk : 73 ≤ k) (m : ℕ) (hm : m ≤ k) (he : Even m)
    (h60 : m < 60) :
    let n := k+k
    let i := m+m
    let b := fun r : ℕ => (i.choose r:ℝ)*((i+r).choose r:ℝ)/(n.choose r:ℝ)
    ((k+m).choose m:ℝ)*(k.choose m:ℝ)/(n.choose i:ℝ) ≤
      1-97/200*b 1 + 7/25*b 2 + b 7/250 +
        (b 9/512 + ∑ t ∈ range n,b (11+2*t)/2^(11+2*t))/5 := by
  intro n i b
  let u := fun j r : ℕ => (j.choose r:ℝ) * ((j+r).choose r:ℝ) / (n.choose r:ℝ) / 2^r
  have hi : i ≤ n := by unfold n i; omega
  have hn : 146 ≤ n := by unfold n; omega
  let charge := fun r : ℕ => if r=0 then (1000:ℤ) else if r=1 then -970
    else if r=2 then 1120 else if r=7 then 512 else if 9 ≤ r ∧ r%2=1 then 200 else 0
  let num := fun i : ℕ => i.factorial / ((i/2).factorial * (i-i/2).factorial)
  let c := fun (i r : ℕ) => (2^i * charge r - 1000*(num i:ℤ)) *
      ((i+r).descFactorial (r+r):ℤ)
  let step := fun (i : ℕ) (p : List ℤ) (r : ℕ) =>
    p.foldr (fun a (g : ℤ → List ℤ) v =>
        (v + (2*(r:ℤ)) * (147-r:ℤ)*a) :: g (2*(r:ℤ)*a))
      (fun v => [v]) (c i r)
  let check := fun i : ℕ =>
    ((List.range (i+1)).foldl (step i) []).all (fun z => decide (0 ≤ z))
  have hall : (List.range 30).all (fun j => check (4*j)) = true := finite_tests
  have hpass : check i = true := by
    obtain ⟨j,hj⟩ := he
    rw [show i = 4*j by unfold i; omega]
    exact List.all_eq_true.mp hall j (List.mem_range.mpr (by omega))
  let a := fun r : ℕ => 2^i*charge r - 1000*(num i:ℤ)
  have ha := horner_sound u (fun _ _ => rfl) i hi hn a (step i) (fun _ _ => rfl) hpass
  have hnum : num i=i.choose m := by
    unfold num
    rw [show i/2=m by unfold i; omega,
      Nat.choose_eq_factorial_div_factorial (show m ≤ i by unfold i; omega)]
  unfold a at ha
  rw [hnum] at ha
  have hz (r : ℕ) (hr : i < r) : u i r=0 := by
    simp [u,Nat.choose_eq_zero_of_lt hr]
  have hv := charge_compare n i m hi (u i) hz (by simp [u]) charge rfl ha
  have hct : 0 < (n.choose i:ℝ) := by exact_mod_cast Nat.choose_pos hi
  have hm0 : ((k+m).choose m:ℝ)*(k.choose m:ℝ)/(n.choose i:ℝ) =
      ((i.choose m:ℝ)/2^i)*(∑ r ∈ range (n+1),u i r) := by
    apply (div_eq_iff hct.ne').mpr
    rw [centre_sum (k:=k) u (fun _ _ => rfl) m hm]
    unfold n i
    ring
  have h1 : u i 1*2=b 1 := by change b 1 / 2^1*2 = _; ring
  have h2 : u i 2*4=b 2 := by change b 2 / 2^2*4 = _; ring
  have h7 : u i 7*128=b 7 := by change b 7 / 2^7*128 = _; ring
  have h9 : u i 9=b 9/512 := by change b 9 / 2^9 = _; norm_num
  rw [h1,h2,h7,h9,← hm0] at hv
  exact hv

theorem scalar (k : ℕ) (hk : 73 ≤ k) : ∀ m : ℕ, m ≤ k → Even m →
      let n := k+k
      let i := m+m
      let b := fun r : ℕ => (i.choose r:ℝ)*((i+r).choose r:ℝ)/(n.choose r:ℝ)
      ((k+m).choose m:ℝ)*(k.choose m:ℝ)/(n.choose i:ℝ) ≤
        1-97/200*b 1 + 7/25*b 2 + b 7/250 +
          (b 9/512 + ∑ t ∈ range n,b (11+2*t)/2^(11+2*t))/5 := by
  intro m hm he
  by_cases h : 60 ≤ m
  · exact large_certificate k hk m hm h
  · exact small_certificate k hk m hm he (by omega)


end FermionTransfer

open FermionTransfer
namespace OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H4_R1_H1_R1

/- The function f records trace-one purities scaled by the binomial.
f a uses the complementary cut p. The two cuts have the same purity.
The two subproblems below are justified mathematically in Sections
3 through 8 of the transfer note. -/

/-- Two-particle stability. This follows from Theorem 1.1 of Goel v4,
https://doi.org/10.5281/zenodo.25452018, since 2k is at least 146. -/
def H1 : Prop :=
  ∀ d k : ℕ, 73 ≤ k → k+k+24 ≤ d → d ≤ 2*(k+k) →
    ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ → (∑ g, ‖Ψ g‖^2)=1 →
    ∀ f : ℕ → ℝ, (∀ p a : ℕ, ∀ h : p+a=k+k,
      f a = ((k+k).choose a : ℝ) *
        purity (fun g : Fin (p+a) → Fin d => Ψ (g ∘ finCongr h.symm))) →
    56/125 * (1-f 1) ≤ 1-f 2

/-- Odd-order estimate. Disjoint words give the favorable sign. Sum the
other terms over a common mode in the natural orbital basis and apply
Cauchy to the two restricted Gram matrices after particle-hole duality.
Use cuts 6 and 8 of Aquila Theorem 1.3 for r = 7 and 9. For r at least 11
use the binomial mass in Lemma 4.2 and 3*sqrt r ≤ r-1. -/
def H2 : Prop :=
  ∀ d k : ℕ, 73 ≤ k → k+k+24 ≤ d → d ≤ 2*(k+k) →
    ∀ Ψ : (Fin (k+k) → Fin d) → ℂ, Antisymmetric Ψ → (∑ g, ‖Ψ g‖^2)=1 →
    ∀ f : ℕ → ℝ, (∀ p a : ℕ, ∀ h : p+a=k+k,
      f a = ((k+k).choose a : ℝ) *
        purity (fun g : Fin (p+a) → Fin d => Ψ (g ∘ finCongr h.symm))) →
    ∀ r : ℕ, 7 ≤ r → r ≤ k+k → Odd r →
      (∑ b ∈ range (r+1),(-1:ℝ)^b * (r.choose b:ℝ) * f b) ≤
        (if r ≤ 9 then (r:ℝ) else (r:ℝ) * (r-1:ℝ)) * (1-f 1)

set_option maxHeartbeats 2600000 in
theorem main : H1 → H2 → OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H4_R1.H1 := by
  classical
  intro h1 h2 d k hk hd hd' U hu hn _ X Y B a b P Q Z crit z _ ha _
  obtain ⟨f,hf⟩ := profile_exists U
  have hh := dense_deficit hk U hu hn f hf (h1 d k hk hd hd' U hu hn f hf)
    (h2 d k hk hd hd' U hu hn f hf) (scalar k hk)
  have hU : B * purity U ≤ 1 := by
    have hm : f k = B * purity U := hf k k rfl
    rw [← hm]
    exact hh.1.trans (sub_le_self _ (mul_nonneg (by norm_num) hh.2))
  obtain ⟨hab,hb,hs⟩ := crit z
  have he := (hs ha).2.2.1
  have hx : Antisymmetric (X z) := projection (fun S => z ∉ S) U hu
  have hy : Antisymmetric (Y z) := projection (fun S => z ∈ S) U hu
  have hno : ∀ f, X z f ≠ 0 → z ∉ univ.image f := by
    intro g hg hg'
    exact hg (if_neg (not_not.mpr hg'))
  have has : ∀ f, Y z f ≠ 0 → z ∈ univ.image f := by
    intro g hg
    by_contra hg'
    exact hg (if_neg hg')
  have hsum : X z + Y z = U := by
    funext g
    by_cases h : z ∈ univ.image g
    · simp only [Pi.add_apply,X,Y,if_neg (not_not.mpr h),if_pos h,zero_add]
    · simp only [Pi.add_apply,X,Y,if_pos h,if_neg h,add_zero]
  have hsplit : P z + Q z + 2*Z z = B * purity U := by
    have ht := split_purity z (X z) (Y z) hx hy hno has
    rw [hsum] at ht
    unfold P Q Z
    rw [ht]
    ring
  rw [critical_eval _ _ _ _ _ hab he,hsplit]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hU hb.le

end OMA.R_fermionic_k_body_purity_slater_maximal_R1_H2_R3_H4_R1_H4_R1_H1_R1

