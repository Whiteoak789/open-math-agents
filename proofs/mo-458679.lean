import OMAStatements.S_mo_458679

open OMA.S_mo_458679

namespace OMA.P_mo_458679

def incAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | c :: cs, 0 => (c + 1) :: cs
  | c :: cs, r + 1 => c :: incAt cs r

lemma incAt_length (cs : List ℕ) (r : ℕ) : (incAt cs r).length = cs.length := by
  induction cs generalizing r with
  | nil => rfl
  | cons c cs ih =>
    cases r with
    | zero => rfl
    | succ r => simp [incAt, ih]

lemma incAt_getD (cs : List ℕ) (r k : ℕ) :
    (incAt cs r).getD k 0 = cs.getD k 0 + (if k < cs.length ∧ k = r then 1 else 0) := by
  induction cs generalizing r k with
  | nil => simp [incAt]
  | cons c cs ih =>
    cases r with
    | zero =>
      cases k with
      | zero => simp [incAt]
      | succ k => simp [incAt]
    | succ r =>
      cases k with
      | zero => simp [incAt]
      | succ k =>
        simp only [incAt, List.getD_cons_succ, List.length_cons]
        rw [ih]
        split_ifs <;> omega

def histAux (m : ℕ) : List (List ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | w :: ws, acc => histAux m ws (incAt acc (maj w % m))

lemma histAux_len (m : ℕ) (ws : List (List ℕ)) (acc : List ℕ) :
    (histAux m ws acc).length = acc.length := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih => simp [histAux, ih, incAt_length]

lemma histAux_getD (m : ℕ) (ws : List (List ℕ)) (acc : List ℕ) (r : ℕ) (hr : r < acc.length) :
    (histAux m ws acc).getD r 0 =
      acc.getD r 0 + (ws.filter (fun w => decide (maj w % m = r))).length := by
  induction ws generalizing acc with
  | nil => simp [histAux]
  | cons w ws ih =>
    simp only [histAux, List.filter_cons]
    rw [ih _ (by rwa [incAt_length]), incAt_getD]
    by_cases h : maj w % m = r <;> simp [hr, h] <;> omega

lemma foldl_histAux_len (m : ℕ) (as : List ℕ) (f : ℕ → List (List ℕ)) (acc : List ℕ) :
    (as.foldl (fun a x => histAux m (f x) a) acc).length = acc.length := by
  induction as generalizing acc with
  | nil => rfl
  | cons a as ih => simp [List.foldl_cons, ih, histAux_len]

lemma foldl_histAux_getD (m : ℕ) (as : List ℕ) (f : ℕ → List (List ℕ)) (acc : List ℕ) (r : ℕ)
    (hr : r < acc.length) :
    (as.foldl (fun a x => histAux m (f x) a) acc).getD r 0 =
      acc.getD r 0 +
        (as.map (fun x => ((f x).filter (fun w => decide (maj w % m = r))).length)).sum := by
  induction as generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (by rwa [histAux_len]), histAux_getD _ _ _ _ hr]
    omega

def totalHist (n : ℕ) (lam : List ℕ) : List ℕ :=
  ((List.range (lam.length + 1)).filter (fun a => isAddable lam a)).foldl
    (fun acc a => histAux (n + 1) (syt (addCell lam a)) acc)
    (List.replicate (n + 1) 0)

lemma totalHist_len (n : ℕ) (lam : List ℕ) : (totalHist n lam).length = n + 1 := by
  simp [totalHist, foldl_histAux_len]

lemma totalHist_getD (n : ℕ) (lam : List ℕ) (r : ℕ) (hr : r ≤ n) :
    (totalHist n lam).getD r 0 =
      (((List.range (lam.length + 1)).filter (fun a => isAddable lam a)).map (fun a =>
        ((syt (addCell lam a)).filter (fun w => decide (maj w % (n + 1) = r))).length)).sum := by
  have hlt : r < (List.replicate (n + 1) 0).length := by simp; omega
  have h := foldl_histAux_getD (n + 1)
    ((List.range (lam.length + 1)).filter (fun a => isAddable lam a))
    (fun a => syt (addCell lam a))
    (List.replicate (n + 1) 0) r hlt
  have h0 : (List.replicate (n + 1) 0).getD r 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, show r < n + 1 by omega]
  simpa [totalHist, h0] using h

def checkLam (n : ℕ) (lam : List ℕ) : Bool :=
  let d := (syt lam).length
  (totalHist n lam).all (fun c => c == d)

def checkAll : Bool :=
  (List.range 8).all (fun n => (partitions n).all (checkLam n))

lemma checkAll_true : checkAll = true := by
  decide +kernel

end OMA.P_mo_458679

theorem OMA.solution : type_of% @OMA.S_mo_458679.main := by
  intro n hn lam hlam r hr
  have h1 : (partitions n).all (OMA.P_mo_458679.checkLam n) = true := by
    have := List.all_eq_true.mp OMA.P_mo_458679.checkAll_true n (by simp; omega)
    exact this
  have h2 : OMA.P_mo_458679.checkLam n lam = true :=
    List.all_eq_true.mp h1 lam hlam
  have hrlt : r < (OMA.P_mo_458679.totalHist n lam).length := by
    rw [OMA.P_mo_458679.totalHist_len]; omega
  have hmem : (OMA.P_mo_458679.totalHist n lam)[r]'hrlt ∈ OMA.P_mo_458679.totalHist n lam :=
    List.getElem_mem hrlt
  have h3 : ((OMA.P_mo_458679.totalHist n lam)[r]'hrlt == (syt lam).length) = true :=
    List.all_eq_true.mp h2 _ hmem
  have h4 : (OMA.P_mo_458679.totalHist n lam)[r]'hrlt = (syt lam).length :=
    eq_of_beq h3
  have h5 : (OMA.P_mo_458679.totalHist n lam).getD r 0 =
      (OMA.P_mo_458679.totalHist n lam)[r]'hrlt := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrlt]
  rw [← OMA.P_mo_458679.totalHist_getD n lam r hr, h5, h4]
