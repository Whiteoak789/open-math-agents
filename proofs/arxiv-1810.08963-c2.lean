import OMAStatements.S_arxiv_1810_08963_c2
import Mathlib

namespace SemiMetric
open OMA.S_arxiv_1810_08963_c2

variable {L : Type} [LinearOrder L] {op : L → L → L}

lemma mono2 (h : IsPOSemigroup op) {a b c d : L} (h1 : a ≤ b) (h2 : c ≤ d) : op a c ≤ op b d :=
  (h.mono _ _ _ h2).trans (by rw [h.comm, h.comm b]; exact h.mono _ _ _ h1)

lemma le_op' (h : IsPOSemigroup op) (a b : L) : b ≤ op a b := by rw [h.comm]; exact h.le_op _ _

/-- all triangles with two vertices in `A` -/
lemma tri (h : IsPOSemigroup op) {V : Type} {A C : Set V} {d : V → V → L} (hU : ∀ x ∉ A, x ∈ C)
    (hA : IsMetricOn op A d) (hC : IsMetricOn op C d) (hsym : ∀ x y, x ≠ y → d x y = d y x)
    (m : ∀ x ∈ A, x ∉ C → ∀ y ∉ A, (∀ a ∈ A ∩ C, d x y ≤ op (d x a) (d y a)) ∧
      ((∀ t, t ≤ d x y) ∨ ∃ a ∈ A ∩ C, op (d x a) (d y a) = d x y))
    (u v w : V) (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    d u v ≤ op (d u w) (d w v) ∧ d u w ≤ op (d u v) (d v w) := by
  by_cases hw : w ∈ A
  · exact ⟨hA.2 u hu w hw v hv huw hvw.symm huv, hA.2 u hu v hv w hw huv hvw huw⟩
  have hwC := hU w hw
  by_cases hh : u ∈ C ∧ v ∈ C
  · exact ⟨hC.2 u hh.1 w hwC v hh.2 huw hvw.symm huv, hC.2 u hh.1 v hh.2 w hwC huv hvw huw⟩
  have ne : ∀ a ∈ A, a ≠ w := fun a ha e => hw (e ▸ ha)
  have G : ∀ a ∈ A ∩ C, ∀ b ∈ A, b ∈ C → a ≠ b → d a b ≤ op (d a w) (d b w) := fun a ha b hb c e => by
    rw [hsym b w (ne b hb)]; exact hC.2 a ha.2 w hwC b c (ne a ha.1) (ne b hb).symm e
  have key : ∀ p ∈ A, p ∉ C → ∀ q ∈ A, p ≠ q → (∀ a ∈ A ∩ C, a ≠ q → d a q ≤ op (d a w) (d q w)) →
      d p q ≤ op (d p w) (d q w) := fun p hp hpC q hq hpq H => by
    rcases (m p hp hpC w hw).2 with ht | ⟨a, ha, he⟩
    · exact (ht _).trans (h.le_op _ _)
    rw [← he]
    by_cases haq : a = q
    · subst haq; exact (h.le_op _ _).trans (h.le_op _ _)
    rw [h.assoc, hsym w a (ne a ha.1).symm]
    exact (hA.2 p hp a ha.1 q hq (fun e => hpC (e ▸ ha.2)) haq hpq).trans (h.mono _ _ _ (H a ha haq))
  have K : ∀ p ∈ A, p ∉ C → ∀ q ∈ A, p ≠ q → d p q ≤ op (d p w) (d q w) := fun p hp hpC q hq hpq =>
    key p hp hpC q hq hpq fun a ha haq => by
      by_cases hqC : q ∈ C
      · exact G a ha q hq hqC haq
      rw [hsym a q haq, h.comm]
      exact key q hq hqC a ha.1 haq.symm fun b hb => G b hb a ha.1 ha.2
  have L1 : ∀ a ∈ A ∩ C, u ≠ a → d u w ≤ op (d u a) (d w a) := fun a ha hua => by
    by_cases huC : u ∈ C
    · rw [hsym w a (ne a ha.1).symm]; exact hC.2 u huC a ha.2 w hwC hua (ne a ha.1) huw
    · exact (m u hu huC w hw).1 a ha
  constructor
  · rw [hsym w v hvw.symm]
    by_cases huC : u ∈ C
    · rw [hsym u v huv, h.comm]
      exact K v hv (fun c => hh ⟨huC, c⟩) u hu huv.symm
    · exact K u hu huC v hv huv
  · by_cases hvC : v ∈ C
    · rw [hsym v w hvw]; exact L1 v ⟨hv, hvC⟩ huv
    rcases (m v hv hvC w hw).2 with ht | ⟨a, ha, he⟩
    · exact (ht _).trans (le_op' h _ _)
    rw [← he]
    by_cases hua : u = a
    · rw [← hua, hsym u w huw]
      exact (le_op' h _ _).trans (le_op' h _ _)
    rw [← h.assoc]
    exact (L1 a ha hua).trans (mono2 h (hA.2 u hu v hv a ha.1 huv (fun e => hvC (e ▸ ha.2)) hua) le_rfl)

lemma amalgam [Finite L] [Nonempty L] (h : IsPOSemigroup op) : StrongAmalgamation op := by
  classical
  intro V _ B₁ B₂ d₁ d₂ hU h1 h2 hag
  obtain ⟨top, htop⟩ := Finite.exists_max (id : L → L)
  choose f f2 f1 using fun S : Set L =>
    Set.exists_min_image (insert top S) id (Set.toFinite _) ⟨top, .inl rfl⟩
  have F : ∀ S, (∀ t, t ≤ f S) ∨ f S ∈ S := fun S => (f2 S).imp_left fun (c : f S = top) t => c ▸ htop t
  have hor : ∀ x, x ∈ B₁ ∨ x ∈ B₂ := fun x => hU.ge trivial
  let e : V → V → L := fun x y => if x ∈ B₁ ∧ y ∈ B₁ then d₁ x y else d₂ x y
  let d : V → V → L := fun x y => if x ∈ B₁ ∧ y ∈ B₁ ∨ x ∈ B₂ ∧ y ∈ B₂ then e x y
    else f ((fun a => op (e x a) (e y a)) '' (B₁ ∩ B₂))
  have e1 : ∀ x ∈ B₁, ∀ y ∈ B₁, x ≠ y → d x y = d₁ x y := fun x hx y hy _ =>
    (if_pos (.inl ⟨hx, hy⟩)).trans (if_pos ⟨hx, hy⟩)
  have e2 : ∀ x ∈ B₂, ∀ y ∈ B₂, x ≠ y → d x y = d₂ x y := fun x hx y hy n =>
    (if_pos (.inr ⟨hx, hy⟩)).trans (ite_eq_right_iff.2 fun c => hag x ⟨c.1, hx⟩ y ⟨c.2, hy⟩ n)
  have hsym : ∀ x y, x ≠ y → d x y = d y x := fun x y n => by
    by_cases c : x ∈ B₁ ∧ y ∈ B₁ ∨ x ∈ B₂ ∧ y ∈ B₂
    · rcases c with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [e1 x hx y hy n, e1 y hy x hx n.symm, h1.1 x hx y hy n]
      · rw [e2 x hx y hy n, e2 y hy x hx n.symm, h2.1 x hx y hy n]
    · simp only [d, and_comm (a := y ∈ _), if_neg c, h.comm]
  have m : ∀ x y, ¬ (x ∈ B₁ ∧ y ∈ B₁ ∨ x ∈ B₂ ∧ y ∈ B₂) →
      (∀ a ∈ B₁ ∩ B₂, d x y ≤ op (d x a) (d y a)) ∧
      ((∀ t, t ≤ d x y) ∨ ∃ a ∈ B₁ ∩ B₂, op (d x a) (d y a) = d x y) := fun x y c => by
    have ed : ∀ x, ∀ a ∈ B₁ ∩ B₂, d x a = e x a := fun x a ha =>
      if_pos ((hor x).imp (⟨·, ha.1⟩) (⟨·, ha.2⟩))
    rw [show d x y = f ((fun a => op (e x a) (e y a)) '' (B₁ ∩ B₂)) from if_neg c]
    refine ⟨fun a ha => ?_, (F _).imp_right fun ⟨a, ha, c⟩ => ⟨a, ha, ?_⟩⟩
    · rw [ed x a ha, ed y a ha]; exact f1 _ _ (.inr ⟨a, ha, rfl⟩)
    · rwa [ed x a ha, ed y a ha]
  have M : ∀ B d', IsMetricOn op B d' → (∀ x ∈ B, ∀ y ∈ B, x ≠ y → d x y = d' x y) →
      IsMetricOn op B d := fun B d' c e => ⟨fun x _ y _ => hsym x y, fun x hx y hy z hz a b n => by
    rw [e x hx y hy a, e y hy z hz b, e x hx z hz n]; exact c.2 x hx y hy z hz a b n⟩
  refine ⟨d, ⟨fun x _ y _ => hsym x y, fun x _ y _ z _ a b c => ?_⟩, e1, e2⟩
  have T : ∀ B : Set V, (∀ u v w, u ∈ B → v ∈ B → u ≠ v → u ≠ w → v ≠ w →
      d u v ≤ op (d u w) (d w v) ∧ d u w ≤ op (d u v) (d v w)) →
      (x ∈ B ∧ y ∈ B ∨ x ∈ B ∧ z ∈ B) ∨ y ∈ B ∧ z ∈ B → d x z ≤ op (d x y) (d y z) := by
    rintro B t ((⟨hx, hy⟩ | ⟨hx, hz⟩) | ⟨hy, hz⟩)
    · exact (t x y z hx hy a c b).2
    · exact (t x z y hx hz c a b.symm).1
    · rw [hsym x z c, hsym x y a, hsym y z b, h.comm]; exact (t z y x hz hy b.symm c.symm a.symm).2
  have := hor x
  have := hor y
  have := hor z
  rcases (by tauto : ((x ∈ B₁ ∧ y ∈ B₁ ∨ x ∈ B₁ ∧ z ∈ B₁) ∨ y ∈ B₁ ∧ z ∈ B₁) ∨
    ((x ∈ B₂ ∧ y ∈ B₂ ∨ x ∈ B₂ ∧ z ∈ B₂) ∨ y ∈ B₂ ∧ z ∈ B₂)) with t | t
  · exact T B₁ (fun u v w => tri h (fun x => (hor x).resolve_left) (M _ _ h1 e1) (M _ _ h2 e2) hsym
      (fun x _ _ y _ => m x y (by tauto)) u v w) t
  · exact T B₂ (fun u v w => tri h (fun x => (hor x).resolve_right) (M _ _ h2 e2) (M _ _ h1 e1) hsym
      (fun x _ _ y _ => by rw [Set.inter_comm]; exact m x y (by tauto)) u v w) t

lemma times_add (h : IsPOSemigroup op) (a : L) (n m : ℕ) :
    op (times op a n) (times op a m) = times op a (n + m + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => exact (h.assoc _ _ _).symm.trans (congrArg (op · a) ih)

lemma arch_of_prim (h : IsPOSemigroup op) (hp : Primitive op) : Archimedean op := by
  intro a b
  refine ((hp {c | ∃ n, c ≤ times op a n} ?_).resolve_left
    (Set.Nonempty.ne_empty ⟨a, 0, le_rfl⟩)).ge trivial
  intro V _ d hd x y z h1 h2 h3 ⟨n, hn⟩ ⟨m, hm⟩
  exact ⟨n + m + 1, (hd.2 x trivial y trivial z trivial h1 h2 h3).trans
    ((mono2 h hn hm).trans_eq (times_add h _ _ _))⟩

lemma prim_of_arch [Finite L] (h : IsPOSemigroup op) (ha : Archimedean op) : Primitive op := by
  intro S hS
  refine S.eq_empty_or_nonempty.imp_right fun hne => ?_
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image S id (Set.toFinite S) hne
  have hmem : ∀ c, c ≤ op s s → c ∈ S := fun c hc =>
    hS (Fin 3) (fun i j => if i.val + j.val = 2 then c else s)
      ⟨fun i _ j _ _ => by simp only [add_comm], fun i _ j _ k _ h1 h2 h3 => by
        dsimp only
        split_ifs <;> first | assumption | exact h.le_op _ _ | exact le_op' h _ _ | omega⟩
      0 1 2 (by decide) (by decide) (by decide) hs hs
  have ht : ∀ n, times op s n ≤ s := Nat.rec le_rfl fun n ih =>
    (mono2 h ih le_rfl).trans (hmax _ (hmem _ le_rfl))
  refine Set.eq_univ_of_forall fun t => ?_
  obtain ⟨n, hn⟩ := ha s t
  exact hmem t (hn.trans ((ht n).trans (h.le_op _ _)))

end SemiMetric

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963_c2.main := by
  intro L _ _ _ op h
  exact ⟨SemiMetric.amalgam h, SemiMetric.arch_of_prim h, SemiMetric.prim_of_arch h⟩
