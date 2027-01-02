import OMAReductions.R_mo_401207_R1

-- Step mo-401207.R1.H2: hypothesis H2 of reduction mo-401207.R1
-- Credit: @megasnappyjay

namespace Mo401207H2

open OMA.S_mo_401207

abbrev EWord := List (ℕ × Bool)
abbrev Step := EWord × ℕ × Bool
abbrev Cert := List Step
abbrev AllCerts := List Cert

def reduceStep (x : ℕ × Bool) (acc : EWord) : EWord :=
  List.casesOn acc [x] fun hd tl =>
    cond (Bool.and (x.1 == hd.1) (x.2 == !hd.2)) tl (x :: hd :: tl)

def wordInBounds (n : ℕ) (w : EWord) : Bool :=
  w.foldl (fun acc p => Bool.and acc (decide (p.1 < n))) true

def stepValid (n : ℕ) (Rs : List EWord) (st : Step) : Bool :=
  Bool.and (wordInBounds n st.1) (decide (st.2.1 < Rs.length))

def stepWord (Rs : List EWord) (st : Step) : EWord :=
  let r := Rs.getD st.2.1 []
  let body := cond st.2.2 r (FreeGroup.invRev r)
  st.1 ++ (body ++ FreeGroup.invRev st.1)

def certWord (Rs : List EWord) (c : Cert) : EWord :=
  c.flatMap (stepWord Rs)

def certValid (n : ℕ) (Rs : List EWord) (c : Cert) : Bool :=
  c.foldl (fun acc st => Bool.and acc (stepValid n Rs st)) true

def checkGen (n : ℕ) (Rs : List EWord) (i : ℕ) (c : Cert) : Bool :=
  Bool.and (certValid n Rs c) (decide (FreeGroup.reduce (certWord Rs c) = [(i, true)]))

def checkAll (n : ℕ) (Rs : List EWord) (certs : AllCerts) : Bool :=
  (List.range n).foldl (fun acc i => Bool.and acc (checkGen n Rs i (certs.getD i []))) true

def test (inp : ℕ × List EWord) (t : ℕ) : Bool :=
  Option.casesOn (Encodable.decode (α := AllCerts) t) false (fun certs => checkAll inp.1 inp.2 certs)

lemma reduceStep_eq (x : ℕ × Bool) (acc : EWord) :
    reduceStep x acc =
      List.casesOn acc [x] fun hd tl =>
        if x.1 = hd.1 ∧ x.2 = !hd.2 then tl else x :: hd :: tl := by
  cases acc with
  | nil => rfl
  | cons hd tl =>
    simp only [reduceStep]
    cases h1 : (x.1 == hd.1) <;> cases h2 : (x.2 == !hd.2)
    · have hne : x.1 ≠ hd.1 := beq_eq_false_iff_ne.mp h1
      simp [hne]
    · have hne : x.1 ≠ hd.1 := beq_eq_false_iff_ne.mp h1
      simp [hne]
    · have hne : x.2 ≠ !hd.2 := beq_eq_false_iff_ne.mp h2
      simp [hne]
    · have he1 : x.1 = hd.1 := beq_iff_eq.mp h1
      have he2 : x.2 = !hd.2 := beq_iff_eq.mp h2
      simp [he1, he2]

lemma reduce_eq_foldr (L : EWord) :
    FreeGroup.reduce L = L.foldr reduceStep [] := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [FreeGroup.reduce.cons, ih, List.foldr_cons, reduceStep_eq]

lemma primrec_invRev : Primrec (FreeGroup.invRev : EWord → EWord) := by
  unfold FreeGroup.invRev
  exact Primrec.list_reverse.comp
    (Primrec.list_map .id
      ((Primrec.fst.comp .snd).pair (Primrec.not.comp (Primrec.snd.comp .snd))).to₂)

lemma primrec_reduceStep : Primrec₂ reduceStep := by
  have h1 : Primrec fun p : (ℕ × Bool) × EWord => p.2 := Primrec.snd
  have h2 : Primrec fun p : (ℕ × Bool) × EWord => [p.1] :=
    Primrec.list_cons.comp .fst (Primrec.const [])
  have h3 : Primrec₂ fun (p : (ℕ × Bool) × EWord) (q : (ℕ × Bool) × EWord) =>
      cond (Bool.and (p.1.1 == q.1.1) (p.1.2 == !q.1.2)) q.2 (p.1 :: q.1 :: q.2) := by
    have hp1 : Primrec fun r : ((ℕ × Bool) × EWord) × ((ℕ × Bool) × EWord) => r.1.1 :=
      Primrec.fst.comp .fst
    have hq1 : Primrec fun r : ((ℕ × Bool) × EWord) × ((ℕ × Bool) × EWord) => r.2.1 :=
      Primrec.fst.comp .snd
    have hq2 : Primrec fun r : ((ℕ × Bool) × EWord) × ((ℕ × Bool) × EWord) => r.2.2 :=
      Primrec.snd.comp .snd
    have hc1 : Primrec fun r : ((ℕ × Bool) × EWord) × ((ℕ × Bool) × EWord) => r.1.1.1 == r.2.1.1 :=
      Primrec.beq.comp (Primrec.fst.comp hp1) (Primrec.fst.comp hq1)
    have hc2 : Primrec fun r : ((ℕ × Bool) × EWord) × ((ℕ × Bool) × EWord) => r.1.1.2 == !r.2.1.2 :=
      Primrec.beq.comp (Primrec.snd.comp hp1) (Primrec.not.comp (Primrec.snd.comp hq1))
    have hcond : Primrec fun r : ((ℕ × Bool) × EWord) × ((ℕ × Bool) × EWord) =>
        Bool.and (r.1.1.1 == r.2.1.1) (r.1.1.2 == !r.2.1.2) :=
      Primrec.and.comp hc1 hc2
    have helse : Primrec fun r : ((ℕ × Bool) × EWord) × ((ℕ × Bool) × EWord) =>
        r.1.1 :: r.2.1 :: r.2.2 :=
      Primrec.list_cons.comp hp1 (Primrec.list_cons.comp hq1 hq2)
    exact (Primrec.cond hcond hq2 helse).to₂
  exact Primrec.list_casesOn h1 h2 h3

lemma primrec_reduce : Primrec (FreeGroup.reduce : EWord → EWord) := by
  refine (Primrec.list_foldr .id (Primrec.const ([] : EWord))
    (primrec_reduceStep.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).of_eq ?_
  intro L
  exact (reduce_eq_foldr L).symm

lemma primrec_wordInBounds : Primrec₂ wordInBounds := by
  unfold wordInBounds
  have hlt : Primrec₂ fun (a b : ℕ) => decide (a < b) := Primrec.nat_lt.decide
  have hf : Primrec fun a : ℕ × EWord => a.2 := Primrec.snd
  have hacc : Primrec fun r : (ℕ × EWord) × (Bool × (ℕ × Bool)) => r.2.1 :=
    Primrec.fst.comp .snd
  have hp1 : Primrec fun r : (ℕ × EWord) × (Bool × (ℕ × Bool)) => r.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp .snd)
  have hn : Primrec fun r : (ℕ × EWord) × (Bool × (ℕ × Bool)) => r.1.1 :=
    Primrec.fst.comp .fst
  exact Primrec.list_foldl hf (Primrec.const true) (Primrec.and.comp hacc (hlt.comp hp1 hn)).to₂

lemma primrec_stepValid :
    Primrec fun x : (ℕ × List EWord) × Step => stepValid x.1.1 x.1.2 x.2 := by
  unfold stepValid
  have hlt : Primrec₂ fun (a b : ℕ) => decide (a < b) := Primrec.nat_lt.decide
  have h1 : Primrec fun x : (ℕ × List EWord) × Step => wordInBounds x.1.1 x.2.1 :=
    primrec_wordInBounds.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)
  have h2 : Primrec fun x : (ℕ × List EWord) × Step => decide (x.2.2.1 < x.1.2.length) :=
    hlt.comp (Primrec.fst.comp (Primrec.snd.comp .snd))
      (Primrec.list_length.comp (Primrec.snd.comp .fst))
  exact Primrec.and.comp h1 h2

lemma primrec_stepWord : Primrec₂ stepWord := by
  unfold stepWord
  have hr : Primrec fun x : List EWord × Step => x.1.getD x.2.2.1 [] :=
    (Primrec.list_getD ([] : EWord)).comp .fst (Primrec.fst.comp (Primrec.snd.comp .snd))
  have hsgn : Primrec fun x : List EWord × Step => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp .snd)
  have hbody : Primrec fun x : List EWord × Step =>
      cond x.2.2.2 (x.1.getD x.2.2.1 []) (FreeGroup.invRev (x.1.getD x.2.2.1 [])) :=
    Primrec.cond hsgn hr (primrec_invRev.comp hr)
  have hg : Primrec fun x : List EWord × Step => x.2.1 :=
    Primrec.fst.comp .snd
  exact Primrec.list_append.comp hg (Primrec.list_append.comp hbody (primrec_invRev.comp hg))

lemma primrec_certWord : Primrec₂ certWord := by
  unfold certWord
  exact Primrec.list_flatMap .snd
    (primrec_stepWord.comp (Primrec.fst.comp .fst) .snd).to₂

lemma primrec_certValid :
    Primrec fun x : (ℕ × List EWord) × Cert => certValid x.1.1 x.1.2 x.2 := by
  unfold certValid
  have hf : Primrec fun x : (ℕ × List EWord) × Cert => x.2 := Primrec.snd
  have hacc : Primrec fun r : ((ℕ × List EWord) × Cert) × (Bool × Step) => r.2.1 :=
    Primrec.fst.comp .snd
  have hsv : Primrec fun r : ((ℕ × List EWord) × Cert) × (Bool × Step) =>
      stepValid r.1.1.1 r.1.1.2 r.2.2 :=
    primrec_stepValid.comp ((Primrec.fst.comp .fst).pair (Primrec.snd.comp .snd))
  exact Primrec.list_foldl hf (Primrec.const true) (Primrec.and.comp hacc hsv).to₂

lemma primrec_checkGen :
    Primrec fun x : ((ℕ × List EWord) × ℕ) × Cert => checkGen x.1.1.1 x.1.1.2 x.1.2 x.2 := by
  unfold checkGen
  have hcv : Primrec fun x : ((ℕ × List EWord) × ℕ) × Cert => certValid x.1.1.1 x.1.1.2 x.2 :=
    primrec_certValid.comp ((Primrec.fst.comp .fst).pair .snd)
  have hred : Primrec fun x : ((ℕ × List EWord) × ℕ) × Cert =>
      FreeGroup.reduce (certWord x.1.1.2 x.2) :=
    primrec_reduce.comp (primrec_certWord.comp (Primrec.snd.comp (Primrec.fst.comp .fst)) .snd)
  have htarget : Primrec fun x : ((ℕ × List EWord) × ℕ) × Cert => [(x.1.2, true)] :=
    Primrec.list_cons.comp
      ((Primrec.snd.comp .fst).pair (Primrec.const true))
      (Primrec.const [])
  have heq : Primrec₂ fun (a b : EWord) => decide (a = b) := Primrec.eq.decide
  exact Primrec.and.comp hcv (heq.comp hred htarget)

lemma primrec_checkAll :
    Primrec fun x : (ℕ × List EWord) × AllCerts => checkAll x.1.1 x.1.2 x.2 := by
  unfold checkAll
  have hf : Primrec fun x : (ℕ × List EWord) × AllCerts => List.range x.1.1 :=
    Primrec.list_range.comp (Primrec.fst.comp .fst)
  have hacc : Primrec fun r : ((ℕ × List EWord) × AllCerts) × (Bool × ℕ) => r.2.1 :=
    Primrec.fst.comp .snd
  have hi : Primrec fun r : ((ℕ × List EWord) × AllCerts) × (Bool × ℕ) => r.2.2 :=
    Primrec.snd.comp .snd
  have hci : Primrec fun r : ((ℕ × List EWord) × AllCerts) × (Bool × ℕ) =>
      r.1.2.getD r.2.2 [] :=
    (Primrec.list_getD ([] : Cert)).comp (Primrec.snd.comp .fst) hi
  have hcg : Primrec fun r : ((ℕ × List EWord) × AllCerts) × (Bool × ℕ) =>
      checkGen r.1.1.1 r.1.1.2 r.2.2 (r.1.2.getD r.2.2 []) :=
    primrec_checkGen.comp (((Primrec.fst.comp .fst).pair hi).pair hci)
  exact Primrec.list_foldl hf (Primrec.const true) (Primrec.and.comp hacc hcg).to₂

lemma primrec_test : Primrec₂ test := by
  unfold test
  refine Primrec.option_casesOn (Primrec.decode.comp .snd) (Primrec.const false) ?_
  exact (primrec_checkAll.comp ((Primrec.fst.comp .fst).pair .snd)).to₂

lemma computable_test : Computable₂ test := primrec_test.to_comp

lemma foldl_and_eq_true {α : Type*} (p : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => Bool.and acc (p x)) init = true ↔
      init = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

lemma wordInBounds_iff (n : ℕ) (w : EWord) :
    wordInBounds n w = true ↔ ∀ p ∈ w, p.1 < n := by
  simp [wordInBounds, foldl_and_eq_true]

lemma stepValid_iff (n : ℕ) (Rs : List EWord) (st : Step) :
    stepValid n Rs st = true ↔ (∀ p ∈ st.1, p.1 < n) ∧ st.2.1 < Rs.length := by
  simp [stepValid, wordInBounds_iff]

lemma certValid_iff (n : ℕ) (Rs : List EWord) (c : Cert) :
    certValid n Rs c = true ↔ ∀ st ∈ c, stepValid n Rs st = true := by
  simp [certValid, foldl_and_eq_true]

lemma checkAll_iff (n : ℕ) (Rs : List EWord) (certs : AllCerts) :
    checkAll n Rs certs = true ↔ ∀ i < n, checkGen n Rs i (certs.getD i []) = true := by
  simp [checkAll, foldl_and_eq_true, List.mem_range]

lemma encodeWord_append {n : ℕ} (w₁ w₂ : Word n) :
    encodeWord (w₁ ++ w₂) = encodeWord w₁ ++ encodeWord w₂ :=
  List.map_append

lemma encodeWord_invRev {n : ℕ} (w : Word n) :
    encodeWord (FreeGroup.invRev w) = FreeGroup.invRev (encodeWord w) := by
  unfold encodeWord FreeGroup.invRev
  rw [List.map_reverse, List.map_map, List.map_map]
  rfl

lemma encodeWord_injective (n : ℕ) : Function.Injective (@encodeWord n) := by
  apply List.map_injective_iff.mpr
  rintro ⟨a, ba⟩ ⟨b, bb⟩ h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) h.2

lemma encodeWord_cons {n : ℕ} (x : Fin n × Bool) (xs : Word n) :
    encodeWord (x :: xs) = (x.1.val, x.2) :: encodeWord xs := rfl

lemma reduce_encodeWord {n : ℕ} (w : Word n) :
    FreeGroup.reduce (encodeWord w) = encodeWord (FreeGroup.reduce w) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [encodeWord_cons, FreeGroup.reduce.cons, FreeGroup.reduce.cons, ih]
    cases h : FreeGroup.reduce xs with
    | nil => rfl
    | cons hd tl =>
      rw [encodeWord_cons]
      have heq : (x.1.val = hd.1.val ∧ x.2 = !hd.2) ↔ (x.1 = hd.1 ∧ x.2 = !hd.2) := by
        simp [Fin.val_inj]
      by_cases hc : x.1 = hd.1 ∧ x.2 = !hd.2
      · simp [hc]
      · have hc' : ¬ (x.1.val = hd.1.val ∧ x.2 = !hd.2) := fun h' => hc (heq.mp h')
        simp [hc, hc', encodeWord_cons]

def liftWord (n : ℕ) (w : EWord) (hw : ∀ p ∈ w, p.1 < n) : Word n :=
  w.attach.map fun ⟨p, hp⟩ => (⟨p.1, hw p hp⟩, p.2)

lemma encodeWord_liftWord (n : ℕ) (w : EWord) (hw : ∀ p ∈ w, p.1 < n) :
    encodeWord (liftWord n w hw) = w := by
  unfold encodeWord liftWord
  rw [List.map_map]
  have h : (fun x : {p // p ∈ w} => ((⟨x.1.1, hw x.1 x.2⟩ : Fin n).val, x.1.2)) =
      (fun x : {p // p ∈ w} => id x.1) := by
    funext ⟨⟨a, b⟩, _⟩; rfl
  change w.attach.map (fun x : {p // p ∈ w} => ((⟨x.1.1, hw x.1 x.2⟩ : Fin n).val, x.1.2)) = w
  rw [h, List.attach_map_val, List.map_id]

lemma stepWord_sound {n : ℕ} (R : List (Word n)) (st : Step)
    (hv : stepValid n (R.map encodeWord) st = true) :
    ∃ w : Word n,
      encodeWord w = stepWord (R.map encodeWord) st ∧
      FreeGroup.mk w ∈ Subgroup.normalClosure (relatorSet R) := by
  rcases st with ⟨g, idx, sgn⟩
  rw [stepValid_iff] at hv
  rcases hv with ⟨hg, hidx⟩
  rw [List.length_map] at hidx
  let g' : Word n := liftWord n g hg
  let r' : Word n := R[idx]
  let body' : Word n := cond sgn r' (FreeGroup.invRev r')
  refine ⟨g' ++ (body' ++ FreeGroup.invRev g'), ?_, ?_⟩
  · have hget : (R.map encodeWord).getD idx [] = encodeWord r' := by
      have hidx' : idx < (R.map encodeWord).length := by simpa using hidx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
      simp [r']
    simp only [stepWord, hget, encodeWord_append, encodeWord_invRev, encodeWord_liftWord, g', body']
    cases sgn <;> simp [encodeWord_invRev]
  · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← mul_assoc]
    have hr_mem : FreeGroup.mk r' ∈ Subgroup.normalClosure (relatorSet R) :=
      Subgroup.subset_normalClosure ⟨r', List.getElem_mem hidx, rfl⟩
    have hbody_mem : FreeGroup.mk body' ∈ Subgroup.normalClosure (relatorSet R) := by
      cases sgn
      · simp only [body', cond_false, ← FreeGroup.inv_mk]
        exact inv_mem hr_mem
      · simpa only [body', cond_true] using hr_mem
    exact (Subgroup.normalClosure_normal (s := relatorSet R)).conj_mem _ hbody_mem (FreeGroup.mk g')

lemma certWord_sound {n : ℕ} (R : List (Word n)) (c : Cert)
    (hv : certValid n (R.map encodeWord) c = true) :
    ∃ w : Word n,
      encodeWord w = certWord (R.map encodeWord) c ∧
      FreeGroup.mk w ∈ Subgroup.normalClosure (relatorSet R) := by
  induction c with
  | nil =>
    exact ⟨[], rfl, one_mem _⟩
  | cons st rest ih =>
    rw [certValid_iff] at hv
    have hv_st : stepValid n (R.map encodeWord) st = true := hv st (List.mem_cons_self)
    have hv_rest : certValid n (R.map encodeWord) rest = true :=
      (certValid_iff n (R.map encodeWord) rest).mpr fun s hs => hv s (List.mem_cons_of_mem _ hs)
    obtain ⟨w₁, hw₁, hm₁⟩ := stepWord_sound R st hv_st
    obtain ⟨w₂, hw₂, hm₂⟩ := ih hv_rest
    refine ⟨w₁ ++ w₂, ?_, ?_⟩
    · simp only [certWord, List.flatMap_cons, encodeWord_append, hw₁, hw₂]
    · rw [← FreeGroup.mul_mk]
      exact mul_mem hm₁ hm₂

def invCert (c : Cert) : Cert :=
  c.reverse.map fun st => (st.1, st.2.1, !st.2.2)

lemma invRev_stepWord (Rs : List EWord) (st : Step) :
    FreeGroup.invRev (stepWord Rs st) = stepWord Rs (st.1, st.2.1, !st.2.2) := by
  rcases st with ⟨g, idx, sgn⟩
  simp only [stepWord, FreeGroup.invRev_append, FreeGroup.invRev_invRev, List.append_assoc]
  cases sgn <;> simp [FreeGroup.invRev_invRev]

lemma invRev_certWord (Rs : List EWord) (c : Cert) :
    FreeGroup.invRev (certWord Rs c) = certWord Rs (invCert c) := by
  induction c with
  | nil => rfl
  | cons st rest ih =>
    calc FreeGroup.invRev (certWord Rs (st :: rest))
        = FreeGroup.invRev (stepWord Rs st ++ certWord Rs rest) := rfl
      _ = FreeGroup.invRev (certWord Rs rest) ++ FreeGroup.invRev (stepWord Rs st) :=
            FreeGroup.invRev_append
      _ = certWord Rs (invCert rest) ++ stepWord Rs (st.1, st.2.1, !st.2.2) := by
            rw [ih, invRev_stepWord]
      _ = certWord Rs (invCert (st :: rest)) := by
            simp [certWord, invCert]

lemma certValid_invCert (n : ℕ) (Rs : List EWord) (c : Cert)
    (hv : certValid n Rs c = true) :
    certValid n Rs (invCert c) = true := by
  rw [certValid_iff] at hv ⊢
  intro st hst
  simp only [invCert, List.mem_map, List.mem_reverse] at hst
  rcases hst with ⟨st₀, hst₀, rfl⟩
  have h := hv st₀ hst₀
  simpa only [stepValid_iff] using (stepValid_iff n Rs st₀).mp h

lemma certValid_append (n : ℕ) (Rs : List EWord) (c₁ c₂ : Cert)
    (h₁ : certValid n Rs c₁ = true) (h₂ : certValid n Rs c₂ = true) :
    certValid n Rs (c₁ ++ c₂) = true := by
  rw [certValid_iff] at h₁ h₂ ⊢
  intro st hst
  rcases List.mem_append.mp hst with hs | hs
  · exact h₁ st hs
  · exact h₂ st hs

lemma normalClosure_complete {n : ℕ} (R : List (Word n)) {x : FreeGroup (Fin n)}
    (hx : x ∈ Subgroup.normalClosure (relatorSet R)) :
    ∃ (c : Cert) (w : Word n),
      certValid n (R.map encodeWord) c = true ∧
      encodeWord w = certWord (R.map encodeWord) c ∧
      FreeGroup.mk w = x := by
  change x ∈ Subgroup.closure (Group.conjugatesOfSet (relatorSet R)) at hx
  refine Subgroup.closure_induction (fun y hy => ?_) ?_ (fun y z _ _ ihy ihz => ?_)
    (fun y _ ihy => ?_) hx
  · rw [Group.mem_conjugatesOfSet_iff] at hy
    rcases hy with ⟨a, ⟨r, hr, rfl⟩, hconj⟩
    rw [isConj_iff] at hconj
    rcases hconj with ⟨g, rfl⟩
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
    let g' : Word n := g.toWord
    let st : Step := (encodeWord g', idx, true)
    refine ⟨[st], g' ++ (R[idx] ++ FreeGroup.invRev g'), ?_, ?_, ?_⟩
    · rw [certValid_iff]
      intro s hs
      rw [List.mem_singleton.mp hs]
      rw [stepValid_iff]
      refine ⟨?_, by simpa using hidx⟩
      intro p hp
      simp only [st, encodeWord, List.mem_map] at hp
      rcases hp with ⟨⟨i, b⟩, _, rfl⟩
      exact i.isLt
    · have hget : (R.map encodeWord).getD idx [] = encodeWord R[idx] := by
        have hidx' : idx < (R.map encodeWord).length := by simpa using hidx
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
        simp
      simp only [certWord, List.flatMap_singleton, stepWord, st, cond_true, hget,
        encodeWord_append, encodeWord_invRev]
    · rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, ← mul_assoc]
      simp [g', FreeGroup.mk_toWord]
  · exact ⟨[], [], rfl, rfl, rfl⟩
  · rcases ihy with ⟨c₁, w₁, hv₁, he₁, hm₁⟩
    rcases ihz with ⟨c₂, w₂, hv₂, he₂, hm₂⟩
    refine ⟨c₁ ++ c₂, w₁ ++ w₂, certValid_append n _ c₁ c₂ hv₁ hv₂, ?_, ?_⟩
    · simp only [certWord, List.flatMap_append, encodeWord_append, he₁, he₂]
    · rw [← FreeGroup.mul_mk, hm₁, hm₂]
  · rcases ihy with ⟨c, w, hv, he, hm⟩
    refine ⟨invCert c, FreeGroup.invRev w, certValid_invCert n _ c hv, ?_, ?_⟩
    · rw [encodeWord_invRev, he, invRev_certWord]
    · rw [← FreeGroup.inv_mk, hm]

lemma test_spec (n : ℕ) (R : List (Word n)) :
    (∃ t, test (n, R.map encodeWord) t = true) ↔
      Subsingleton (PresentedGroup (relatorSet R)) := by
  constructor
  · rintro ⟨t, ht⟩
    unfold test at ht
    cases hdec : Encodable.decode (α := AllCerts) t with
    | none => simp [hdec] at ht
    | some certs =>
      simp only [hdec] at ht
      rw [checkAll_iff] at ht
      have hgen : ∀ i : Fin n, FreeGroup.of i ∈ Subgroup.normalClosure (relatorSet R) := by
        intro i
        have hi := ht i.val i.isLt
        simp only [checkGen, Bool.and_eq_true, decide_eq_true_eq] at hi
        obtain ⟨w, hw, hmem⟩ := certWord_sound R (certs.getD i.val []) hi.1
        have hred : FreeGroup.reduce w = [(i, true)] := by
          apply encodeWord_injective n
          rw [← reduce_encodeWord, hw, hi.2]
          rfl
        have hmk : FreeGroup.mk w = FreeGroup.of i := by
          apply FreeGroup.reduce.exact
          rw [hred]
          rfl
        rwa [← hmk]
      have hall : ∀ x : FreeGroup (Fin n), x ∈ Subgroup.normalClosure (relatorSet R) := by
        intro x
        refine FreeGroup.induction_on x (one_mem _) hgen (fun a ha => inv_mem ha)
          (fun _ _ ha hb => mul_mem ha hb)
      have hone : ∀ a : PresentedGroup (relatorSet R), a = 1 := by
        intro a
        rcases PresentedGroup.mk_surjective (relatorSet R) a with ⟨x, rfl⟩
        exact PresentedGroup.mk_eq_one_iff.mpr (hall x)
      exact ⟨fun a b => (hone a).trans (hone b).symm⟩
  · intro hsub
    have hgen : ∀ i : Fin n, ∃ c : Cert, checkGen n (R.map encodeWord) i.val c = true := by
      intro i
      have h1 : PresentedGroup.mk (relatorSet R) (FreeGroup.of i) = 1 :=
        Subsingleton.elim _ _
      have hmem : FreeGroup.of i ∈ Subgroup.normalClosure (relatorSet R) :=
        PresentedGroup.mk_eq_one_iff.mp h1
      obtain ⟨c, w, hv, hw, hmk⟩ := normalClosure_complete R hmem
      refine ⟨c, ?_⟩
      simp only [checkGen, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hv, ?_⟩
      rw [← hw, reduce_encodeWord]
      have hred : FreeGroup.reduce w = [(i, true)] := by
        have h := FreeGroup.reduce.sound (L₁ := w) (L₂ := [(i, true)]) hmk
        simpa [FreeGroup.reduce_singleton] using h
      rw [hred]
      rfl
    choose f hf using hgen
    let certs : AllCerts := List.ofFn f
    refine ⟨Encodable.encode certs, ?_⟩
    unfold test
    rw [Encodable.encodek]
    rw [checkAll_iff]
    intro i hi
    have hget : certs.getD i [] = f ⟨i, hi⟩ := by
      have hlt : i < certs.length := by simp [certs, hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      simp [certs]
    rw [hget]
    exact hf ⟨i, hi⟩

end Mo401207H2

theorem OMA.solution : OMA.R_mo_401207_R1.H2 :=
  ⟨Mo401207H2.test, Mo401207H2.computable_test, Mo401207H2.test_spec⟩
