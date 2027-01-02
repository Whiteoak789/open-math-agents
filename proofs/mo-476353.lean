import OMAStatements.S_mo_476353
import Mathlib

-- Problem: mo-476353
-- Upstream: https://mathoverflow.net/questions/476353
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_476353

theorem OMA.solution : type_of% @OMA.S_mo_476353.main := by
  constructor
  · intro T D N k
    have n0 {m} : VanishesNearNbhd T D N m (D.zero m) :=
      ⟨fun _ => True, ⟨T.isOpen_univ, fun _ _ => trivial⟩, D.vanishes_zero ..⟩
    have nA {m} {a b : D.Form m} : VanishesNearNbhd T D N m a → VanishesNearNbhd T D N m b →
        VanishesNearNbhd T D N m (D.add m a b)
      | ⟨U, ⟨hu, nu⟩, au⟩, ⟨V, ⟨hv, nv⟩, bv⟩ =>
        ⟨fun x => U x ∧ V x, ⟨T.isOpen_inter U V hu hv, fun x h => ⟨nu x h, nv x h⟩⟩,
          D.vanishes_add _ _ _ _ (D.vanishes_mono _ _ U _ (fun _ h => h.1) au)
            (D.vanishes_mono _ _ V _ (fun _ h => h.2) bv)⟩
    have nN {m} {a : D.Form m} : VanishesNearNbhd T D N m a → VanishesNearNbhd T D N m (D.neg m a)
      | ⟨U, h, v⟩ => ⟨U, h, D.vanishes_neg _ _ _ v⟩
    have nD {m} {a : D.Form m} : VanishesNearNbhd T D N m a → VanishesNearNbhd T D N (m + 1) (D.d m a)
      | ⟨U, h, v⟩ => ⟨U, h, D.vanishes_d _ _ _ h.1 v⟩
    have cancel {m} (a b : D.Form m) : D.add m (D.add m a (D.neg m b)) b = a := by
      rw [D.add_assoc, D.add_comm m (D.neg m b), D.add_neg_cancel, D.add_comm, D.zero_add]
    let nearClass : GermForm T D N k → Prop := Quot.lift (VanishesNearNbhd T D N k) fun a b h => propext
      ⟨fun ha => by
        have v := nA (nN h) ha
        generalize he : D.add k a (D.neg k b) = c at v
        have e : D.add k c b = a := he ▸ cancel a b
        rwa [← e, ← D.add_assoc, D.add_comm k (D.neg k c), D.add_neg_cancel, D.zero_add] at v,
       fun hb => cancel a b ▸ nA h hb⟩
    let germDiff m : GermForm T D N m → GermForm T D N (m + 1) :=
      Quot.lift (fun a => Quot.mk (GermRel T D N (m + 1)) (D.d m a)) fun a b h =>
        Quot.sound (by have v := nD h; rwa [D.d_add, D.d_neg] at v)
    refine ⟨n0, fun _ _ => nA, fun _ => nN, fun _ => nD,
      ⟨fun m x => ⟨D.d m x.1, nD x.2⟩, fun _ _ => rfl, fun m x => D.d_comp m x.1⟩,
      ⟨fun _ _ h => Subtype.ext h, fun c => Quot.inductionOn c fun b => ⟨b, rfl⟩, fun b =>
        ⟨fun h => ⟨⟨b, Eq.mpr (congrArg nearClass h) n0⟩, rfl⟩,
         fun ⟨x, hx⟩ => hx ▸ Quot.sound (nA x.2 (nN n0))⟩⟩,
      germDiff, fun _ _ => rfl, fun m z => Quot.inductionOn z fun a =>
        congrArg (Quot.mk (GermRel T D N (m + 2))) (D.d_comp m a)⟩
  · let sp : TopSpace := ⟨Bool, fun _ => True, trivial, fun _ _ _ _ => trivial⟩
    let fm : DeRhamComplex sp :=
      ⟨fun _ => Bool → ℤ, fun _ => 0, fun _ a b => a + b, fun _ a => -a,
       fun _ => add_assoc, fun _ => add_comm, fun _ => zero_add, fun _ => add_neg_cancel,
       fun _ _ => 0, by intros; simp, by intros; simp, by intros; rfl,
       fun _ a U => ∀ x, U x → a x = 0, by intros; rfl,
       fun _ _ _ _ ha hb x hx => by simp only [Pi.add_apply, ha x hx, hb x hx, add_zero],
       fun _ _ _ ha x hx => by simp only [Pi.neg_apply, ha x hx, neg_zero],
       fun _ _ _ _ h ha x hx => ha x (h x hx), by intros; rfl⟩
    let N : sp.X → Prop := fun x => x = false
    exact ⟨sp, fm, N, ⟨⟨fun x : Bool => if x then (1 : ℤ) else 0,
      ⟨N, ⟨trivial, fun _ h => h⟩, fun x hx => by subst hx; rfl⟩⟩,
      fun h => one_ne_zero (congrFun h true)⟩,
      ⟨fun _ => (1 : ℤ), fun ⟨_, h, v⟩ => one_ne_zero (v false (h.2 false rfl))⟩⟩
