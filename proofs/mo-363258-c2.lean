import OMAStatements.S_mo_363258_c2
import Mathlib

open OMA.S_mo_363258_c2

namespace P363258

variable {C : Type} [AddCommGroup C] (X : CircleChains C)

theorem cw (f : C →+ C) (z : ℕ →₀ C) (n : ℕ) : coeffwise f z n = f (z n) := rfl

theorem mu0 (z : ℕ →₀ C) : mulU z 0 = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

theorem muS (z : ℕ →₀ C) (n : ℕ) : mulU z (n + 1) = z n :=
  Finsupp.mapDomain_apply Nat.succ_injective _ _

theorem ca0 (z : ℕ →₀ C) : cartan X z 0 = X.b (z 0) := by
  change coeffwise X.b z 0 - mulU (coeffwise X.j z) 0 = _
  rw [cw, mu0, sub_zero]

theorem caS (z : ℕ →₀ C) (n : ℕ) : cartan X z (n + 1) = X.b (z (n + 1)) - X.j (z n) := by
  change coeffwise X.b z (n + 1) - mulU (coeffwise X.j z) (n + 1) = _
  rw [cw, muS, cw]

theorem ca_ca (z : ℕ →₀ C) : cartan X (cartan X z) = 0 := by
  ext n
  rcases n with _ | _ | n
  · rw [ca0, ca0, X.b_b]; rfl
  · rw [caS, caS, ca0, map_sub, X.b_b, zero_sub, ← neg_add', X.b_j, neg_zero]; rfl
  · rw [caS, caS, caS, map_sub, map_sub, X.b_b, X.j_j, zero_sub, sub_zero, ← neg_add', X.b_j, neg_zero]; rfl

theorem bs (c : C) : X.b (X.s c) = -X.s (X.b c) := by rw [X.s_b, neg_neg]
theorem js (c : C) : X.j (X.s c) = -X.s (X.j c) := by rw [X.s_j, neg_neg]
theorem jb (c : C) : X.j (X.b c) = -X.b (X.j c) := by
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact X.b_j c

/-- two elements of `C ⊗ W` agree if their coefficients do -/
theorem ext2 {p q : (ℕ →₀ C) × (ℕ →₀ C)} (h0 : p.1 0 = q.1 0) (h1 : ∀ n, p.1 (n + 1) = q.1 (n + 1))
    (h2 : ∀ n, p.2 n = q.2 n) : p = q := by
  refine Prod.ext (Finsupp.ext fun n => ?_) (Finsupp.ext h2)
  rcases n with _ | n
  exacts [h0, h1 n]

theorem add1 (p q : (ℕ →₀ C) × (ℕ →₀ C)) (n : ℕ) : (p + q).1 n = p.1 n + q.1 n := rfl
theorem add2 (p q : (ℕ →₀ C) × (ℕ →₀ C)) (n : ℕ) : (p + q).2 n = p.2 n + q.2 n := rfl

theorem D0 (p) : (weilD X p).1 0 = X.b (p.1 0) := by
  simp [weilD, cw, mu0]
theorem DS (p) (n : ℕ) : (weilD X p).1 (n + 1) = X.b (p.1 (n + 1)) + X.s (p.2 n) := by
  simp [weilD, cw, muS]
theorem D2 (p) (n : ℕ) : (weilD X p).2 n = X.b (p.2 n) := rfl
theorem J1 (p) (n : ℕ) : (weilJ X p).1 n = X.j (p.1 n) + X.s (p.2 n) := rfl
theorem J2 (p) (n : ℕ) : (weilJ X p).2 n = X.j (p.2 n) := rfl

theorem JJ (p) : weilJ X (weilJ X p) = 0 := by
  apply ext2
  · rw [J1, J1, J2, map_add, X.j_j, js]; simp
  · intro n; rw [J1, J1, J2, map_add, X.j_j, js]; simp
  · intro n; rw [J2, J2, X.j_j]; rfl

theorem J_zero {p} (hp : weilJ X p = 0) (n : ℕ) : p.2 n = -X.s (X.j (p.1 n)) := by
  have h := J1 X p n
  rw [hp] at h
  have h' : X.s (p.2 n) = -X.j (p.1 n) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
  rw [← X.s_s (p.2 n), h', map_neg]

theorem J_of (z : ℕ →₀ C) : weilJ X (z, -coeffwise X.s (coeffwise X.j z)) = 0 := by
  have h1 : ∀ n, X.j (z n) + X.s (-X.s (X.j (z n))) = 0 := fun n => by
    rw [map_neg, X.s_s, add_neg_cancel]
  apply ext2
  · exact h1 0
  · exact fun n => h1 _
  · intro n
    change X.j (-X.s (X.j (z n))) = 0
    rw [map_neg, js, X.j_j]; simp

theorem DJ (p) : weilD X (weilJ X p) + weilJ X (weilD X p) = 0 := by
  apply ext2
  · change _ = (0 : C)
    rw [add1, D0, J1, J1, D0, D2, map_add X.b, bs, jb]
    abel
  · intro n
    change _ = (0 : C)
    rw [add1, DS, J1, J1, DS, D2, J2, map_add X.b, map_add X.j, bs, jb, js]
    abel
  · intro n
    change _ = (0 : C)
    rw [add2, D2, J2, J2, D2, jb]
    abel

/-- an element whose Cartan boundary is constant can be moved to a constant -/
theorem reduce (hj : ∀ c, X.j c = 0 → ∃ a, X.j a = c) (N : ℕ) : ∀ z : ℕ →₀ C, (∀ n, N < n → z n = 0) →
    (∀ n, cartan X z (n + 1) = 0) →
    ∃ w a, X.j a = 0 ∧ z + cartan X w = Finsupp.single 0 a := by
  induction N with
  | zero =>
    intro z hz hc
    refine ⟨0, z 0, ?_, ?_⟩
    · have := hc 0
      rw [caS, hz _ (by omega), map_zero, zero_sub, neg_eq_zero] at this
      exact this
    · rw [map_zero, add_zero]
      ext n
      rcases n with _ | n
      · simp
      · rw [hz _ (by omega)]; simp
  | succ N ih =>
    intro z hz hc
    have h1 := hc (N + 1)
    rw [caS, hz _ (by omega), map_zero, zero_sub, neg_eq_zero] at h1
    obtain ⟨w0, hw0⟩ := hj _ h1
    obtain ⟨w, a, ha, h⟩ := ih (z + cartan X (Finsupp.single N w0)) (by
      intro n hn
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Finsupp.add_apply, caS, Finsupp.single_eq_of_ne (by omega), map_zero, zero_sub]
      by_cases e : n = N
      · subst e; rw [Finsupp.single_eq_same, hw0, add_neg_cancel]
      · rw [Finsupp.single_eq_of_ne e, map_zero, hz _ (by omega)]; simp) (by
      intro n
      have e : cartan X (z + cartan X (Finsupp.single N w0)) = cartan X z := by
        rw [map_add (cartan X), ca_ca, add_zero]
      rw [e, hc])
    exact ⟨Finsupp.single N w0 + w, a, ha, by rw [map_add (cartan X), ← add_assoc, h]⟩

theorem ca_single (c : C) (hc : X.j c = 0) :
    cartan X (Finsupp.single 0 c) = Finsupp.single 0 (X.b c) := by
  ext n
  rcases n with _ | n
  · rw [ca0]; simp
  · rw [caS]
    rcases n with _ | n
    · simp [Finsupp.single_apply, hc]
    · simp [Finsupp.single_apply]

end P363258

open P363258 in
theorem OMA.solution : type_of% @OMA.S_mo_363258_c2.main := by
  intro C _ X
  refine ⟨ca_ca X, ⟨?_, DJ X, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, fun hj => ⟨ca_single X, ?_, ?_⟩⟩
  · intro p
    apply ext2
    · rw [D0, D0, X.b_b]; rfl
    · intro n; rw [DS, DS, D2, map_add, X.b_b, bs]; simp
    · intro n; rw [D2, D2, X.b_b]; rfl
  · intro p
    refine ⟨fun h => ⟨(0, coeffwise X.s p.1), ?_⟩, ?_⟩
    · have h1 : ∀ n, X.j 0 + X.s (X.s (p.1 n)) = p.1 n := fun n => by rw [map_zero, zero_add, X.s_s]
      refine ext2 (h1 0) (fun n => h1 _) fun n => ?_
      rw [J_zero X h]
      exact js X _
    · rintro ⟨q, rfl⟩
      exact JJ X q
  · intro c
    apply ext2
    · rw [D0]; simp
    · intro n; rw [DS]; simp
    · intro n; rw [D2]; simp
  · rintro c ⟨q, hq⟩
    refine ⟨q.1 0, ?_⟩
    rw [← D0, hq]; simp
  · intro p hp
    have h0 := D0 X p
    have h2 := D2 X p
    have hS := DS X p
    simp only [hp] at h0 h2 hS
    refine ⟨p.1 0, (0, (coeffwise X.s p.1).comapDomain Nat.succ Nat.succ_injective.injOn), h0.symm, ?_⟩
    have hc : ∀ n, ((coeffwise X.s p.1).comapDomain Nat.succ Nat.succ_injective.injOn) n =
      X.s (p.1 (n + 1)) := fun n => rfl
    apply ext2
    · rw [add1, D0]; simp
    · intro n
      rw [add1, DS, hc, X.s_s]; simp
    · intro n
      rw [add2, D2, hc, bs]
      have h3 : X.b (p.1 (n + 1)) = -X.s (p.2 n) := by
        rw [eq_neg_iff_add_eq_zero]; exact (hS n).symm
      rw [h3, map_neg, X.s_s]; simp
  · intro z
    refine ⟨(z, -coeffwise X.s (coeffwise X.j z)), ⟨J_of X z, rfl⟩, ?_⟩
    rintro p ⟨hp, rfl⟩
    exact Prod.ext rfl (Finsupp.ext fun n => J_zero X hp n)
  · intro p hp
    have h := DJ X p
    have h0 : weilD X 0 = 0 := by
      apply ext2
      · rw [D0]; simp
      · intro n; rw [DS]; simp
      · intro n; rw [D2]; simp
    rw [hp, h0, zero_add] at h
    refine ⟨h, Finsupp.ext fun n => ?_⟩
    rcases n with _ | n
    · rw [D0, ca0]
    · rw [DS, caS, J_zero X hp, map_neg, X.s_s, sub_eq_add_neg]
  · rintro c hc ⟨z, hz⟩
    obtain ⟨w, a, ha, h⟩ := reduce X hj (z.support.sup id) z (fun n hn => by
      by_contra h
      exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)) (not_le.2 hn)) (fun n => by
      rw [hz]; simp)
    refine ⟨a, ha, ?_⟩
    have h1 := congrArg (cartan X) h
    rw [map_add (cartan X), ca_ca, add_zero, hz, ca_single X a ha] at h1
    exact (Finsupp.single_injective 0 h1).symm
  · intro z hz
    obtain ⟨w, a, ha, h⟩ := reduce X hj (z.support.sup id) z (fun n hn => by
      by_contra h
      exact absurd (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)) (not_le.2 hn)) (fun n => by
      rw [hz]; simp)
    refine ⟨a, -w, ha, ?_, ?_⟩
    · have h1 := congrArg (cartan X) h
      rw [map_add (cartan X), ca_ca, add_zero, hz, ca_single X a ha] at h1
      have h2 := DFunLike.congr_fun h1 0
      simpa using h2.symm
    · rw [← h, map_neg (cartan X)]; abel
