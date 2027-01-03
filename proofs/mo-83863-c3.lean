import OMAStatements.S_mo_83863_c3

/-!
The quaternion presentation is from mo-83863-c2. The proof computes the tame
residues at all prime divisors and constructs pairwise nonisomorphic
indecomposable modules on a free module of rank four over the center.

For the module family, the first generator acts by multiplication by a
square root of `a` on two copies of the quadratic algebra. The second acts
by a matrix followed by the involution of that quadratic algebra. After
specializing to the parameter line, its image is contained in the image of
the cube of the first generator. This containment distinguishes the
parameters. Over the fraction field, the division algebra acts on each
module with dimension one, which proves indecomposability over the order.
-/

namespace OMA.P_mo_83863_c3

open OMA.S_mo_83863_c3 PowerSeries Quaternion

variable {k : Type} [Field k]

private abbrev O := Option Unit
private noncomputable def equiv : MvPowerSeries O k ≃ₐ[k] R k :=
  MvPowerSeries.optionEquivLeft Unit k

private noncomputable def shiftArgs (t : k) : O → MvPowerSeries O k
  | none => MvPowerSeries.X none + MvPowerSeries.C t * MvPowerSeries.X (some ())
  | some i => MvPowerSeries.X (some i)

private theorem hasShift (t : k) : MvPowerSeries.HasSubst (shiftArgs t) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_nilpotent
  intro i
  cases i <;> simp [shiftArgs]

private noncomputable def shiftM (t : k) : MvPowerSeries O k →ₐ[k] MvPowerSeries O k :=
  MvPowerSeries.substAlgHom (hasShift t)

private theorem shiftM_X (t : k) (i : O) :
    shiftM t (MvPowerSeries.X i) = shiftArgs t i :=
  MvPowerSeries.substAlgHom_X (hasShift t) i

private theorem shiftM_cancel (t : k) (x : MvPowerSeries O k) :
    shiftM (-t) (shiftM t x) = x := by
  change MvPowerSeries.substAlgHom (hasShift (-t))
    (MvPowerSeries.substAlgHom (hasShift t) x) = x
  rw [MvPowerSeries.substAlgHom_comp_substAlgHom_apply]
  have h : (fun i => shiftM (-t) (shiftArgs t i)) = MvPowerSeries.X := by
    funext i
    cases i with
    | none =>
      simp only [shiftArgs, map_add, map_mul, shiftM_X]
      rw [show shiftM (-t) (MvPowerSeries.C t) = MvPowerSeries.C t from
        (shiftM (-t)).commutes t]
      simp [shiftArgs]
    | some i => simp [shiftArgs, shiftM_X]
  rw [MvPowerSeries.coe_substAlgHom]
  change MvPowerSeries.subst (fun i => shiftM (-t) (shiftArgs t i)) x = x
  rw [h, ← MvPowerSeries.map_algebraMap_eq_subst_X]
  simp

private noncomputable def shift (t : k) : R k →ₐ[k] R k :=
  equiv.toAlgHom.comp ((shiftM t).comp equiv.symm.toAlgHom)

private theorem shift_cancel (t : k) (x : R k) : shift (-t) (shift t x) = x := by
  change equiv (shiftM (-t) (equiv.symm (equiv (shiftM t (equiv.symm x))))) = x
  rw [AlgEquiv.symm_apply_apply, shiftM_cancel, AlgEquiv.apply_symm_apply]

private theorem shift_inj (t : k) : Function.Injective (shift t) := by
  intro x y h
  simpa only [shift_cancel] using congrArg (shift (-t)) h

private theorem shift_surj (t : k) : Function.Surjective (shift t) := by
  intro x
  exact ⟨shift (-t) x, by simpa using shift_cancel (-t) x⟩

private theorem shift_u (t : k) : shift t (u k) = u k := by
  have h : equiv (MvPowerSeries.X (some ())) = u k :=
    MvPowerSeries.optionEquivLeft_X_some ..
  change equiv (shiftM t (equiv.symm (u k))) = u k
  rw [← h, AlgEquiv.symm_apply_apply, shiftM_X]
  rfl

private theorem shift_v (t : k) : shift t (v k) = v k + C (C t) * u k := by
  have h : equiv (MvPowerSeries.X none) = v k :=
    MvPowerSeries.optionEquivLeft_X_none ..
  change equiv (shiftM t (equiv.symm (v k))) = _
  rw [← h, AlgEquiv.symm_apply_apply, shiftM_X]
  simp [shiftArgs, equiv, u, v, MvPowerSeries.optionEquivLeft_C, PowerSeries.C, PowerSeries.X]

private theorem shift_C (s t : k) : shift s (C (C t)) = C (C t) := by
  simpa [PowerSeries.algebraMap_apply, PowerSeries.C] using (shift s).commutes t

private theorem shift_line (s t : k) :
    shift s (line k t) = v k + C (C s) * u k - C (C t) * u k := by
  simp [line, shift_u, shift_v, shift_C]

noncomputable def ev (t : k) : R k →+* PowerSeries k :=
  (constantCoeff (R := PowerSeries k)).comp (shift t).toRingHom

theorem ev_surj (t : k) : Function.Surjective (ev t) :=
  fun x => by
    obtain ⟨y, hy⟩ := shift_surj t (C x)
    exact ⟨y, by change constantCoeff (shift t y) = x; rw [hy, constantCoeff_C]⟩

theorem ev_u (t : k) : ev t (u k) = X := by
  change constantCoeff (shift t (u k)) = X
  rw [shift_u, u, constantCoeff_C]

theorem ev_v (t : k) : ev t (v k) = C t * X := by
  change constantCoeff (shift t (v k)) = _
  rw [shift_v, map_add, map_mul, v, u]
  simp

theorem ev_C (s t : k) : ev s (C (C t)) = C t := by
  simp [ev, shift_C]

theorem ev_line (s t : k) : ev s (line k t) = C (s - t) * X := by
  simp [line, ev_u, ev_v, ev_C, sub_mul]

theorem ev_iff (t : k) (x : R k) : ev t x = 0 ↔ line k t ∣ x := by
  change constantCoeff (shift t x) = 0 ↔ _
  rw [← X_dvd_iff]
  have h : shift t (line k t) = X := by
    rw [shift_line]; simp [v]
  rw [← h]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := shift_surj t y
    exact ⟨z, shift_inj t (hy.trans (map_mul _ _ _).symm)⟩
  · rintro ⟨z, rfl⟩
    exact ⟨shift t z, map_mul _ _ _⟩

theorem line_ne_zero (t : k) : line k t ≠ 0 := by
  intro h
  have := shift_line t t
  rw [h, map_zero, add_sub_cancel_right, v] at this
  exact X_ne_zero this.symm

theorem line_prime (t : k) : Prime (line k t) := by
  refine ⟨line_ne_zero t, ?_, ?_⟩
  · intro h
    have h' := (ev t).isUnit_map h
    rw [(ev_iff t _).2 (dvd_refl _)] at h'
    exact not_isUnit_zero h'
  · intro x y h
    have h' := (ev_iff t _).2 h
    rw [map_mul, mul_eq_zero, ev_iff, ev_iff] at h'
    exact h'

theorem line_not_dvd {s t : k} (h : s ≠ t) : ¬ line k s ∣ line k t := by
  rw [← ev_iff, ev_line]
  exact mul_ne_zero (fun hh => sub_ne_zero.mpr h (C_injective (hh.trans (map_zero C).symm))) X_ne_zero

end OMA.P_mo_83863_c3

namespace OMA.P_mo_83863_c3

open OMA.S_mo_83863_c3 PowerSeries Quaternion

variable {k : Type} [Field k]

theorem square_odd {c : k} (hc : c ≠ 0) (n : ℕ) :
    ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k))
      (C c * X ^ (2 * n + 1))) := by
  rintro ⟨z, hz⟩
  obtain ⟨r, s, hs, hz'⟩ := IsFractionRing.div_surjective (PowerSeries k) z
  have hs' : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have hm := IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k))
  have hsm : algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) s ≠ 0 :=
    fun h => hs' (hm (h.trans (map_zero _).symm))
  rw [← hz'] at hz
  have h : (C c * X ^ (2 * n + 1)) * (s * s) = r * r := by
    apply hm
    simp only [map_mul]
    field_simp [hsm] at hz
    simpa [map_mul, sq] using hz
  have hcu : IsUnit (C c) := C.isUnit_map (isUnit_iff_ne_zero.mpr hc)
  have hr : r ≠ 0 := by
    intro h0
    simpa [h0, hs', X_ne_zero, hcu.ne_zero] using h
  have ho := congrArg PowerSeries.order h
  rw [order_mul, order_mul, order_mul, order_mul, order_X_pow, order_zero_of_unit hcu,
    zero_add] at ho
  rw [← ENat.natCast_toNat (order_eq_top.not.mpr hs'),
    ← ENat.natCast_toNat (order_eq_top.not.mpr hr)] at ho
  norm_cast at ho
  omega

variable [CharZero k]

noncomputable def roots (ζ : k) : Fin 4 → k := ![1, -1, ζ, -ζ]

theorem roots_inj {ζ : k} (hζ : ζ ^ 2 = -1) : Function.Injective (roots ζ) := by
  have h0 : ζ ≠ 0 := by intro h; simp [h] at hζ
  have h1 : ζ ≠ 1 := by intro h; rw [h] at hζ; norm_num at hζ
  have h2 : ζ ≠ -1 := by intro h; rw [h] at hζ; norm_num at hζ
  have h3 : ζ ≠ -ζ := by
    intro h
    apply h0
    have hh : (2 : k) * ζ = 0 := by linear_combination h
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  have h4 : -ζ ≠ 1 := by intro h; apply h2; linear_combination -h
  have h5 : -ζ ≠ -1 := by simpa using h1
  have h6 : (-1 : k) ≠ 1 := by norm_num
  intro i j
  fin_cases i <;> fin_cases j <;> simp [roots, h1, h2, h3, h4, h5, h6,
    Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6]

theorem ab_curve : a k * b k = v k ^ 4 - u k ^ 4 := by
  simp [a, b, line]
  ring

theorem b_product {ζ : k} (hζ : ζ ^ 2 = -1) :
    b k = line k (-1) * line k ζ * line k (-ζ) := by
  have hC : (C (C ζ) : R k) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, hζ]
    simp
  simp only [b, line, map_neg, map_one]
  calc
    _ = (v k + u k) * (v k ^ 2 - (C (C ζ)) ^ 2 * u k ^ 2) := by rw [hC]; ring
    _ = _ := by ring

theorem ab_product {ζ : k} (hζ : ζ ^ 2 = -1) :
    a k * b k = ∏ n, line k (roots ζ n) := by
  rw [b_product hζ, Fin.prod_univ_four]
  change line k 1 * (line k (-1) * line k ζ * line k (-ζ)) = _
  change _ = line k 1 * line k (-1) * line k ζ * line k (-ζ)
  ring

theorem ev_b_one : ev (1 : k) (b k) = C (4 : k) * X ^ 3 := by
  simp [b, ev_u, ev_v]
  rw [map_ofNat]
  ring

theorem ev_a (t : k) : ev t (a k) = C (t - 1) * X :=
  ev_line _ _

theorem nonsquare_a {t : k} (ht : t ≠ 1) :
    ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev t (a k))) := by
  rw [ev_a]
  simpa using square_odd (sub_ne_zero.mpr ht) 0

theorem nonsquare_b :
    ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev 1 (b k))) := by
  rw [ev_b_one]
  exact square_odd (by norm_num : (4 : k) ≠ 0) 1

theorem ramification [IsAlgClosed k] :
    ∃ ζ : k, ζ ^ 2 = -1 ∧
      Function.Injective (roots ζ) ∧
      a k * b k = v k ^ 4 - u k ^ 4 ∧
      a k * b k = ∏ n, line k (roots ζ n) ∧
      ∀ n, ∃ f : R k →+* PowerSeries k,
        Function.Surjective f ∧
        (∀ x, f x = 0 ↔ line k (roots ζ n) ∣ x) ∧
        f (u k) = X ∧ f (v k) = C (roots ζ n) * X ∧
        if n = 0 then
          f (a k) = 0 ∧
          ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (f (b k)))
        else
          f (b k) = 0 ∧
          ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (f (a k))) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by decide)
  refine ⟨ζ, hζ, roots_inj hζ, ab_curve, ab_product hζ, fun n => ?_⟩
  refine ⟨ev (roots ζ n), ev_surj _, ev_iff _, ev_u _, ev_v _, ?_⟩
  split
  · subst n
    change ev 1 (a k) = 0 ∧ _
    exact ⟨(ev_iff 1 _).2 (dvd_refl _), nonsquare_b⟩
  · rename_i hn
    refine ⟨(ev_iff _ _).2 ?_, nonsquare_a (fun h => hn (roots_inj hζ h))⟩
    rw [b_product hζ]
    fin_cases n
    · exact False.elim (hn rfl)
    · exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _

end OMA.P_mo_83863_c3

namespace OMA.P_mo_83863_c3

open OMA.S_mo_83863_c3 PowerSeries Quaternion

variable {k : Type} [Field k]

def form {A : Type*} [CommRing A] (a b x y z w : A) : A :=
  (x ^ 2 - b * z ^ 2) - a * (y ^ 2 - b * w ^ 2)

noncomputable def norm (x : Q k) : K k :=
  form (algebraMap (R k) (K k) (a k)) (algebraMap (R k) (K k) (b k))
    x.re x.imI x.imJ x.imK

theorem norm_eq (x : Q k) : x * star x = algebraMap (K k) (Q k) (norm x) := by
  rw [QuaternionAlgebra.mul_star_eq_coe]
  congr 1
  simp [norm, form]
  ring

theorem form_swap {A : Type*} [CommRing A] (a b x y z w : A) :
    form a b x y z w = form b a x z y w := by unfold form; ring

theorem form_scale {A : Type*} [CommRing A] (a b d x y z w : A) :
    form a b (d*x) (d*y) (d*z) (d*w) = d^2 * form a b x y z w := by
  unfold form
  ring

theorem map_form {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a b x y z w : A) :
    f (form a b x y z w) = form (f a) (f b) (f x) (f y) (f z) (f w) := by simp [form]

private theorem anisotropic_pair {t : k} {d x z : R k}
    (hd : ¬IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev t d)))
    (h : ev t (x ^ 2 - d * z ^ 2) = 0) : ev t x = 0 ∧ ev t z = 0 := by
  let f := algebraMap (PowerSeries k) (FractionRing (PowerSeries k))
  have hf := IsFractionRing.injective (PowerSeries k) (FractionRing (PowerSeries k))
  have hh : f (ev t x) ^ 2 = f (ev t d) * f (ev t z) ^ 2 := by
    have H := congrArg f h
    simp only [map_sub, map_mul, map_pow, map_zero, sub_eq_zero] at H
    exact H
  by_cases hz : ev t z = 0
  · have he : f (ev t x) = 0 := by simpa [hz] using hh
    exact ⟨hf (he.trans (map_zero f).symm), hz⟩
  · have hzf : f (ev t z) ≠ 0 := fun h0 => hz (hf (h0.trans (map_zero f).symm))
    exfalso
    apply hd
    refine ⟨f (ev t x) / f (ev t z), ?_⟩
    rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hzf), ← hh]

theorem form_divisibility {t : k} {d b' x y z w : R k}
    (hd : ¬line k t ∣ d)
    (hb : ¬IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev t b')))
    (h : line k t ^ 2 ∣ form (line k t * d) b' x y z w) :
    line k t ∣ x ∧ line k t ∣ y ∧ line k t ∣ z ∧ line k t ∣ w := by
  let p := line k t
  have hp : ev t p = 0 := (ev_iff t _).2 (dvd_refl _)
  have he : ev t (x ^ 2 - b' * z ^ 2) = 0 := by
    obtain ⟨q, hq⟩ := h
    have H := congrArg (ev t) hq
    change _ = ev t (p ^ 2 * q) at H
    simpa [form, ← show p = line k t from rfl, hp] using H
  obtain ⟨hx, hz⟩ := anisotropic_pair hb he
  obtain ⟨x', rfl⟩ := (ev_iff t _).1 hx
  obtain ⟨z', rfl⟩ := (ev_iff t _).1 hz
  have h' : p * p ∣ p * (p * (x' ^ 2 - b' * z' ^ 2) - d * (y ^ 2 - b' * w ^ 2)) := by
    rw [← sq, ← show form (p * d) b' (p*x') y (p*z') w =
      p * (p * (x' ^ 2 - b' * z' ^ 2) - d * (y ^ 2 - b' * w ^ 2)) by
        unfold form; ring]
    exact h
  have hh := (mul_dvd_mul_iff_left (line_ne_zero t)).1 h'
  have H := (ev_iff t _).2 hh
  simp only [map_sub, map_mul, hp, zero_mul, zero_sub, neg_eq_zero] at H
  have hdn : ev t d ≠ 0 := fun hh => hd ((ev_iff t _).mp hh)
  have hh' : ev t (y ^ 2 - b' * w ^ 2) = 0 := by simpa only [map_sub, map_mul] using (mul_eq_zero.mp H).resolve_left hdn
  obtain ⟨hy, hw⟩ := anisotropic_pair hb hh'
  exact ⟨dvd_mul_right _ _, (ev_iff t _).1 hy, dvd_mul_right _ _, (ev_iff t _).1 hw⟩

variable [CharZero k]

private theorem form_zero_dvd (x y z w : R k) (h : form (a k) (b k) x y z w = 0) :
    ∀ n : ℕ, a k ^ n ∣ x ∧ a k ^ n ∣ y ∧ a k ^ n ∣ z ∧ a k ^ n ∣ w := by
  have step (x y z w : R k) (h : form (a k) (b k) x y z w = 0) :
      a k ∣ x ∧ a k ∣ y ∧ a k ∣ z ∧ a k ∣ w := by
    apply form_divisibility (t := 1) (d := 1) (fun h => (line_prime (k := k) 1).not_isUnit
      (isUnit_of_dvd_one h)) nonsquare_b
    rw [mul_one, ← a, h]
    exact dvd_zero _
  intro n
  induction n generalizing x y z w with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩, ⟨z', rfl⟩, ⟨w', rfl⟩⟩ := step x y z w h
    rw [form_scale] at h
    have hn := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (line_ne_zero 1))
    obtain ⟨h1, h2, h3, h4⟩ := ih _ _ _ _ hn
    simpa only [pow_succ', mul_dvd_mul_iff_left (line_ne_zero (k := k) 1)] using
      (show a k * a k ^ n ∣ a k * x' ∧ a k * a k ^ n ∣ a k * y' ∧
        a k * a k ^ n ∣ a k * z' ∧ a k * a k ^ n ∣ a k * w' from
        ⟨mul_dvd_mul_left _ h1, mul_dvd_mul_left _ h2, mul_dvd_mul_left _ h3,
          mul_dvd_mul_left _ h4⟩)

theorem form_zero (x y z w : R k) (h : form (a k) (b k) x y z w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have z0 (r : R k) (hd : ∀ n : ℕ, a k ^ n ∣ r) : r = 0 := by
    by_contra h0
    have H := FiniteMultiplicity.of_prime_left (line_prime (k := k) 1) h0
    exact H.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (hd _)
  exact ⟨z0 _ (fun n => (form_zero_dvd x y z w h n).1),
    z0 _ (fun n => (form_zero_dvd x y z w h n).2.1),
    z0 _ (fun n => (form_zero_dvd x y z w h n).2.2.1),
    z0 _ (fun n => (form_zero_dvd x y z w h n).2.2.2)⟩

theorem norm_ne_zero (x : Q k) (hx : x ≠ 0) : norm x ≠ 0 := by
  intro h
  let f := algebraMap (R k) (K k)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (R k)) (QuaternionAlgebra.linearEquivTuple _ _ _ x)
  have h0 := hd (0 : Fin 4)
  have h1 := hd (1 : Fin 4)
  have h2 := hd (2 : Fin 4)
  have h3 := hd (3 : Fin 4)
  obtain ⟨r, hr⟩ := h0
  obtain ⟨s, hs⟩ := h1
  obtain ⟨t, ht⟩ := h2
  obtain ⟨u', hu⟩ := h3
  change f r = (d : R k) • x.re at hr
  change f s = (d : R k) • x.imI at hs
  change f t = (d : R k) • x.imJ at ht
  change f u' = (d : R k) • x.imK at hu
  simp only [Algebra.smul_def] at hr hs ht hu
  have hh : form (a k) (b k) r s t u' = 0 := by
    apply IsFractionRing.injective (R k) (K k)
    rw [map_form, hr, hs, ht, hu, form_scale, ← norm, h, mul_zero, map_zero]
  obtain ⟨rfl, rfl, rfl, rfl⟩ := form_zero r s t u' hh
  have hd' : f (d : R k) ≠ 0 := fun h => nonZeroDivisors.ne_zero d.prop
    (IsFractionRing.injective (R k) (K k) (h.trans (map_zero _).symm))
  apply hx
  ext <;> simp_all

theorem division (x : Q k) (hx : x ≠ 0) : IsUnit x := by
  have h := norm_ne_zero x hx
  refine ⟨⟨x, (norm x)⁻¹ • star x, ?_, ?_⟩, rfl⟩
  · rw [Algebra.mul_smul_comm, norm_eq, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h, map_one]
  · rw [Algebra.smul_mul_assoc, star_comm_self', norm_eq, Algebra.smul_def,
        ← map_mul, inv_mul_cancel₀ h, map_one]

end OMA.P_mo_83863_c3

namespace OMA.P_mo_83863_c3

open OMA.S_mo_83863_c3 PowerSeries Quaternion

variable {k : Type} [Field k]

noncomputable abbrev fK : R k →+* K k := algebraMap (R k) (K k)
noncomputable abbrev fQ : K k →+* Q k := algebraMap (K k) (Q k)

theorem incl_inj : Function.Injective (inclusion k) := by
  intro x y h
  have hf := IsFractionRing.injective (R k) (K k)
  exact QuaternionAlgebra.ext (hf (congrArg QuaternionAlgebra.re h))
    (hf (congrArg QuaternionAlgebra.imI h)) (hf (congrArg QuaternionAlgebra.imJ h))
    (hf (congrArg QuaternionAlgebra.imK h))

theorem incl_integral (x : Λ k) : IsIntegral (R k) (inclusion k x) :=
  (IsIntegral.of_finite (R k) x).map (inclusion k)

private theorem integral_star {x : Q k} (hx : IsIntegral (R k) x) :
    IsIntegral (R k) (star x) := by
  obtain ⟨P, hp, hx⟩ := hx
  refine ⟨P, hp, ?_⟩
  apply MulOpposite.op_injective
  change MulOpposite.op (Polynomial.aeval (star x) P) = MulOpposite.op 0
  rw [← Polynomial.aeval_op_apply]
  let e : Q k →ₐ[R k] (Q k)ᵐᵒᵖ :=
    (QuaternionAlgebra.starAe (R := K k)).toAlgHom.restrictScalars (R k)
  change Polynomial.aeval (e x) P = MulOpposite.op 0
  change Polynomial.aeval x P = 0 at hx
  simp [Polynomial.aeval_algHom_apply, hx]

set_option maxHeartbeats 700000 in
private theorem integral_sum_prod {x : Q k} (hx : IsIntegral (R k) x) :
    IsIntegral (R k) (x + star x) ∧ IsIntegral (R k) (x * star x) := by
  let s : Set (Q k) := {x, star x}
  let B := Algebra.adjoin (R k) s
  letI : CommRing B := Algebra.adjoinCommRingOfComm (R k) (s := s) (by
    intro i hi j hj
    have hi' : i = x ∨ i = star x := by simpa [s] using hi
    have hj' : j = x ∨ j = star x := by simpa [s] using hj
    rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj' <;> rw [hi', hj']
    · exact (star_comm_self' x).symm
    · exact star_comm_self' x)
  let X : B := ⟨x, Algebra.subset_adjoin (by simp [s])⟩
  let Y : B := ⟨star x, Algebra.subset_adjoin (by simp [s])⟩
  have hX : IsIntegral (R k) X :=
    (isIntegral_algHom_iff B.val Subtype.val_injective).1 hx
  have hY : IsIntegral (R k) Y :=
    (isIntegral_algHom_iff B.val Subtype.val_injective).1 (integral_star hx)
  exact ⟨(hX.add hY).map B.val, (hX.mul hY).map B.val⟩

private theorem integral_scalar {z : K k} (h : IsIntegral (R k) (fQ z)) :
    ∃ r : R k, fK r = z := by
  let e : K k →ₐ[R k] Q k := (Algebra.ofId (K k) (Q k)).restrictScalars (R k)
  exact IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff e e.injective).1 h)

private theorem norm_integer {x : Q k} (hx : IsIntegral (R k) x) :
    ∃ r : R k, fK r = norm x :=
  integral_scalar (norm_eq x ▸ (integral_sum_prod hx).2)

variable [CharZero k]

private theorem re_integer {x : Q k} (hx : IsIntegral (R k) x) :
    ∃ r : R k, fK r = x.re := by
  have h : x + star x = fQ (2 * x.re) := by
    rw [QuaternionAlgebra.self_add_star', zero_mul, add_zero]
    rfl
  obtain ⟨r, hr⟩ := integral_scalar (h ▸ (integral_sum_prod hx).1)
  let e : k →+* R k := C.comp C
  have hu : IsUnit (2 : R k) := by
    rw [← map_ofNat e]
    exact e.isUnit_map (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : k) ≠ 0))
  obtain ⟨d, hd⟩ := (hu.dvd : (2 : R k) ∣ r)
  refine ⟨d, ?_⟩
  have htwo : (2 : K k) ≠ 0 := by
    have HH := (fK (k := k)).isUnit_map hu
    rw [map_ofNat] at HH
    exact HH.ne_zero
  rw [hd, map_mul, map_ofNat, mul_right_inj' htwo] at hr
  exact hr

private theorem b_ne_zero : b k ≠ 0 := by
  intro h
  have H := ev_b_one (k := k)
  rw [h, map_zero] at H
  exact mul_ne_zero (by simp) (pow_ne_zero 3 X_ne_zero) H.symm

private theorem each_factor_dvd {ζ : k} (hζ : ζ ^ 2 = -1) (r : R k)
    (h : ∀ n, line k (roots ζ n) ∣ r) : a k * b k ∣ r := by
  rw [ab_product hζ]
  apply Finset.prod_dvd_of_isRelPrime
  · intro i _ j _ hij
    exact (line_prime (roots ζ i)).irreducible.isRelPrime_iff_not_dvd.mpr
      (line_not_dvd (fun he => hij (roots_inj hζ he)))
  · exact fun i _ => h i

private theorem each_coord {ζ : k} (hζ : ζ ^ 2 = -1) {x y z w t : R k}
    (h : form (a k) (b k) x y z w = (a k * b k)^2 * t) :
    (a k * b k ∣ x) ∧ (a k * b k ∣ y) ∧ (a k * b k ∣ z) ∧ (a k * b k ∣ w) := by
  have each (n : Fin 4) : line k (roots ζ n) ∣ x ∧ line k (roots ζ n) ∣ y ∧
      line k (roots ζ n) ∣ z ∧ line k (roots ζ n) ∣ w := by
    let p := line k (roots ζ n)
    have hp : p ∣ a k * b k := by
      rw [ab_product hζ]
      exact Finset.dvd_prod_of_mem (line k ∘ roots ζ) (Finset.mem_univ n)
    have hdiv : p^2 ∣ form (a k) (b k) x y z w := by
      rw [h]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hp 2) _
    by_cases hn : n = 0
    · subst n
      exact form_divisibility (t := 1) (d := 1)
        (fun H => (line_prime (k := k) 1).not_isUnit (isUnit_of_dvd_one H))
        nonsquare_b (by
          rw [mul_one]
          exact hdiv)
    · let S := Finset.univ.erase (0 : Fin 4)
      let D := ∏ m ∈ S.erase n, line k (roots ζ m)
      have hnS : n ∈ S := Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩
      have hb : b k = p * D := by
        have h' : a k * b k = a k * ∏ m ∈ S, line k (roots ζ m) := by
          rw [ab_product hζ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 4))]
          rfl
        have he := mul_left_cancel₀ (line_ne_zero (k := k) 1) h'
        change b k = line k (roots ζ n) * ∏ m ∈ S.erase n, line k (roots ζ m)
        exact he.trans (Finset.mul_prod_erase S (fun m => line k (roots ζ m)) hnS).symm
      have hD : ¬p ∣ D := by
        intro h0
        obtain ⟨m, hm, hd⟩ := ((line_prime (roots ζ n)).dvd_finsetProd_iff (fun m => line k (roots ζ m))).mp h0
        exact line_not_dvd (fun he => (Finset.mem_erase.mp hm).1 ((roots_inj hζ he).symm)) hd
      have hs : roots ζ n ≠ 1 := fun he => hn (roots_inj hζ he)
      rw [form_swap, hb] at hdiv
      obtain ⟨h0, h2, h1, h3⟩ := form_divisibility hD (nonsquare_a hs) hdiv
      exact ⟨h0, h1, h2, h3⟩
  exact ⟨each_factor_dvd hζ _ fun n => (each n).1,
    each_factor_dvd hζ _ fun n => (each n).2.1,
    each_factor_dvd hζ _ fun n => (each n).2.2.1,
    each_factor_dvd hζ _ fun n => (each n).2.2.2⟩

theorem maximality [IsAlgClosed k] (Γ : Subalgebra (R k) (Q k)) (hle : (inclusion k).range ≤ Γ)
    (hint : ∀ x ∈ Γ, IsIntegral (R k) x) :
    Γ = (inclusion k).range := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by decide)
  apply le_antisymm _ hle
  intro x hx
  let i : Λ k := ⟨0, 1, 0, 0⟩
  let j : Λ k := ⟨0, 0, 1, 0⟩
  let ij : Λ k := ⟨0, 0, 0, 1⟩
  have hg (q : Λ k) : IsIntegral (R k) ((inclusion k q) * x) :=
    hint _ (Γ.mul_mem (hle ⟨q, rfl⟩) hx)
  obtain ⟨r0, hr0⟩ := re_integer (hint _ hx)
  obtain ⟨r1, hr1⟩ := re_integer (hg i)
  obtain ⟨r2, hr2⟩ := re_integer (hg j)
  obtain ⟨r3, hr3⟩ := re_integer (hg ij)
  obtain ⟨N, hN⟩ := norm_integer (hint _ hx)
  let d := a k * b k
  have h0 : fK (d*r0) = fK d * x.re := by rw [map_mul, hr0]
  have h1 : fK ((b k)*r1) = fK d * x.imI := by
    rw [map_mul, hr1, show d = a k * b k from rfl, map_mul]
    simp [i, inclusion]
    ring
  have h2 : fK ((a k)*r2) = fK d * x.imJ := by
    rw [map_mul, hr2, show d = a k * b k from rfl, map_mul]
    simp [j, inclusion]
    ring
  have h3 : fK (-r3) = fK d * x.imK := by
    rw [map_neg, hr3, show d = a k * b k from rfl, map_mul]
    simp [ij, inclusion]
  have hform : form (a k) (b k) (d*r0) ((b k)*r1) ((a k)*r2) (-r3) = d^2 * N := by
    apply IsFractionRing.injective (R k) (K k)
    rw [map_form, h0, h1, h2, h3, form_scale, ← norm]
    simp only [map_mul, map_pow, hN]
  obtain ⟨⟨s0, hs0⟩, ⟨s1, hs1⟩, ⟨s2, hs2⟩, ⟨s3, hs3⟩⟩ := each_coord hζ hform
  have hd : fK d ≠ 0 := by
    simp [d, line_ne_zero (k := k) 1, b_ne_zero (k := k), a]
  have eq_coord {r s : R k} {z : K k} (h : fK r = fK d * z) (hr : r = d * s) :
      fK s = z := by rw [hr, map_mul, mul_right_inj' hd] at h; exact h
  exact ⟨⟨s0,s1,s2,s3⟩, QuaternionAlgebra.ext (eq_coord h0 hs0) (eq_coord h1 hs1)
    (eq_coord h2 hs2) (eq_coord h3 hs3)⟩

end OMA.P_mo_83863_c3

namespace OMA.P_mo_83863_c3

open OMA.S_mo_83863_c3 PowerSeries Quaternion

variable {A : Type*} [CommRing A]

abbrev Mat (A : Type*) := Matrix (Fin 4) (Fin 4) A

def imat (a : A) : Mat A :=
  !![0, a, 0, 0; 1, 0, 0, 0; 0, 0, 0, a; 0, 0, 1, 0]

def jmat (a h q r : A) : Mat A :=
  !![0, -a*h, q, 0; h, 0, 0, -q; r, 0, 0, -a*h; 0, -r, h, 0]

theorem imat_sq (a : A) : imat a * imat a = a • (1 : Mat A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [imat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem jmat_sq (a b h q r : A) (H : q*r = b + a*h^2) :
    jmat a h q r * jmat a h q r = b • (1 : Mat A) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    first | linear_combination H | ring

theorem imat_jmat (a h q r : A) :
    jmat a h q r * imat a = -(imat a * jmat a h q r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [imat, jmat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

def repBasis (a b h q r : A) (H : q*r = b + a*h^2) :
    QuaternionAlgebra.Basis (Mat A) a 0 b where
  i := imat a
  j := jmat a h q r
  k := imat a * jmat a h q r
  i_mul_i := by simp [imat_sq]
  j_mul_j := jmat_sq a b h q r H
  i_mul_j := rfl
  j_mul_i := by simp [imat_jmat]

theorem map_imat {B : Type*} [CommRing B] (f : A →+* B) (a : A) :
    (imat a).map f = imat (f a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [imat]

theorem map_jmat {B : Type*} [CommRing B] (f : A →+* B) (a h q r : A) :
    (jmat a h q r).map f = jmat (f a) (f h) (f q) (f r) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jmat]

def qi (a b : A) : ℍ[A,a,b] := ⟨0,1,0,0⟩
def qj (a b : A) : ℍ[A,a,b] := ⟨0,0,1,0⟩

@[simp] theorem repBasis_i {a' b' h q r : A} {H : q*r = b' + a'*h^2} :
    (repBasis a' b' h q r H).liftHom (qi a' b') = imat a' := by
  simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, qi, repBasis]

@[simp] theorem repBasis_j {a' b' h q r : A} {H : q*r = b' + a'*h^2} :
    (repBasis a' b' h q r H).liftHom (qj a' b') = jmat a' h q r := by
  simp [QuaternionAlgebra.Basis.liftHom, QuaternionAlgebra.Basis.lift, qj, repBasis]

variable {k : Type} [Field k] [IsAlgClosed k]

abbrev Param (k : Type) [Field k] := {t : k // t ≠ 1}

noncomputable def emb (c : k) : R k := C (C c)

private theorem exists_c (s : Param k) :
    ∃ c : k, (s.val ^ 3 + s.val ^ 2 + s.val + 1) + (s.val - 1) * c ^ 2 = 0 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(s.val ^ 3 + s.val ^ 2 + s.val + 1) / (s.val - 1)) (n := 2) (by decide)
  refine ⟨c, ?_⟩
  rw [hc]
  field_simp [sub_ne_zero.mpr s.prop]
  ring

noncomputable def c (s : Param k) : k := (exists_c s).choose

theorem c_spec (s : Param k) :
    (s.val ^ 3 + s.val ^ 2 + s.val + 1) + (s.val - 1) * c s ^ 2 = 0 :=
  (exists_c s).choose_spec

noncomputable def hRep (s : Param k) : R k := emb (c s) * u k

noncomputable def rRep (s : Param k) : R k :=
  v k ^ 2 + emb (s.val + 1) * u k * v k +
    emb (s.val ^ 2 + s.val + 1 + c s ^ 2) * u k ^ 2

theorem rep_relation (s : Param k) :
    line k s.val * rRep s = b k + a k * hRep s ^ 2 := by
  have h := congrArg (fun x : k => (C (C x) : R k)) (c_spec s)
  change (C.comp C : k →+* R k) _ = (C.comp C : k →+* R k) 0 at h
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_one,
    RingHom.comp_apply] at h
  simp only [rRep, hRep, a, line, b, emb, map_add, map_one, map_pow]
  linear_combination -(u k)^3 * h

noncomputable def familyBasis (s : Param k) :
    QuaternionAlgebra.Basis (Mat (R k)) (a k) 0 (b k) :=
  repBasis _ _ _ _ _ (rep_relation s)

noncomputable def matLin (A : Type*) [CommRing A] :
    Mat A ≃ₐ[A] Module.End A (Fin 4 → A) :=
  Matrix.toLinAlgEquiv (Pi.basisFun A (Fin 4))

noncomputable def family (s : Param k) : Rep k :=
  (matLin (R k)).toAlgHom.comp (familyBasis s).liftHom

theorem map_pow_mat {B : Type*} [CommRing B] (f : A →+* B) (M : Mat A) (n : ℕ) :
    (M ^ n).map f = (M.map f) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, Matrix.map_mul, ih]

theorem jmat_factor (a d e : A) :
    jmat a (a*d) 0 (a^2*e) =
      (imat a)^3 * !![d,0,0,0; 0,-d,0,0; 0,-a*e,d,0; e,0,0,-d] := by
  have h1 : imat a ^ 2 = a • (1 : Mat A) := by rw [sq, imat_sq]
  rw [pow_succ (imat a) 2, h1, Matrix.smul_mul, one_mul,
    Matrix.smul_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jmat, imat, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem imat_pow3_entry (a : A) (M : Mat A) :
    ((imat a)^3 * M) 0 2 = a^2 * M 1 2 := by
  have h1 : imat a ^ 2 = a • (1 : Mat A) := by rw [sq, imat_sq]
  rw [pow_succ (imat a) 2, h1, Matrix.smul_mul, one_mul,
    Matrix.smul_mul]
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four, imat]
  ring

end OMA.P_mo_83863_c3

namespace OMA.P_mo_83863_c3

open OMA.S_mo_83863_c3 PowerSeries Quaternion

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

private theorem ev_hRep (s : Param k) :
    ev s.val (hRep s) = ev s.val (a k) * C (c s / (s.val - 1)) := by
  rw [hRep, map_mul, ev_u, emb, ev_C, ev_a, mul_comm (C (s.val-1) : PowerSeries k) X,
    mul_assoc, ← map_mul, mul_comm (s.val - 1), div_mul_cancel₀ _ (sub_ne_zero.mpr s.prop), mul_comm]

private theorem ev_rRep (s : Param k) :
    ev s.val (rRep s) = ev s.val (a k)^2 *
      C ((3*s.val^2 + 2*s.val + 1 + c s^2) / (s.val-1)^2) := by
  have h0 : ev s.val (rRep s) = C (3*s.val^2 + 2*s.val + 1 + c s^2) * X^2 := by
    simp [rRep, emb, ev_C, ev_u, ev_v, map_ofNat]
    ring
  rw [h0, ev_a, mul_pow, mul_comm ((C (s.val-1) : PowerSeries k)^2), mul_assoc,
    ← map_pow, ← map_mul, mul_comm ((s.val - 1)^2), div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr s.prop)), mul_comm]

private theorem specializing (s : Param k) :
    ∃ M : Mat (PowerSeries k),
      (jmat (a k) (hRep s) (line k s.val) (rRep s)).map (ev s.val) =
        (imat (ev s.val (a k)))^3 * M := by
  rw [map_jmat, ev_line, sub_self, map_zero, zero_mul, ev_hRep, ev_rRep]
  exact ⟨_, jmat_factor _ _ _⟩

theorem family_inj (s t : Param k) (H : Isomorphic k (family s) (family t)) : s = t := by
  obtain ⟨e, he⟩ := H
  let E := matLin (R k)
  let U : Mat (R k) := E.symm e.toLinearMap
  let U' : Mat (R k) := E.symm e.symm.toLinearMap
  have h_inv : U * U' = 1 := by
    apply E.injective
    simp only [map_mul, map_one, U, U', AlgEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro z
    exact e.apply_symm_apply z
  have hc (x : Λ k) : U * (familyBasis s).liftHom x = (familyBasis t).liftHom x * U := by
    apply E.injective
    simp only [map_mul, U, AlgEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro z
    exact he x z
  let I := imat (a k)
  let J (t : Param k) := jmat (a k) (hRep t) (line k t.val) (rRep t)
  have hi : Commute U I := by simpa only [Commute, SemiconjBy, I, familyBasis, repBasis_i] using hc (qi (a k) (b k))
  have hj : U * J s = J t * U := by simpa only [J, familyBasis, repBasis_j] using hc (qj (a k) (b k))
  let f := ev s.val
  have hi' : Commute (U.map f) (imat (f (a k))) := by
    have h := congrArg (fun M : Mat (R k) => M.map f) hi.eq
    simpa [Commute, SemiconjBy, Matrix.map_mul, I, map_imat] using h
  have hj' : U.map f * (J s).map f = (J t).map f * U.map f := by
    simpa [Matrix.map_mul] using congrArg (fun M : Mat (R k) => M.map f) hj
  have hv' : U.map f * U'.map f = 1 := by
    simpa [Matrix.map_mul] using congrArg (fun M : Mat (R k) => M.map f) h_inv
  obtain ⟨M, hM⟩ := specializing s
  have heq : (J t).map f = (imat (f (a k)))^3 * (U.map f * M * U'.map f) := calc
    _ = ((J t).map f * U.map f) * U'.map f := by rw [mul_assoc, hv', mul_one]
    _ = (U.map f * (J s).map f) * U'.map f := by rw [hj']
    _ = _ := by
      rw [show (J s).map f = _ from hM, ← mul_assoc (U.map f), (hi'.pow_right 3).eq]
      simp only [mul_assoc]
  have heq' := congrArg (fun M : Mat (PowerSeries k) => M 0 2) heq
  change ((J t).map f) 0 2 = _ at heq'
  rw [map_jmat, imat_pow3_entry] at heq'
  change f (line k t.val) = _ at heq'
  change ev s.val (line k t.val) = (ev s.val (a k))^2 * _ at heq'
  rw [ev_line, ev_a, mul_pow] at heq'
  have hz := congrArg (coeff 1) heq'
  have hz' : s.val - t.val = 0 := by
    have hr (z : PowerSeries k) :
        coeff 1 (((C (s.val - 1))^2 * X^2) * z) = 0 := by
      rw [mul_comm ((C (s.val - 1))^2 : PowerSeries k), mul_assoc, coeff_X_pow_mul']
      norm_num
    simpa only [coeff_C_mul, coeff_X, if_true, mul_one, hr] using hz
  exact Subtype.ext (sub_eq_zero.mp hz')

private theorem rank_one_idempotent (ρ : Q k →ₐ[K k] Module.End (K k) (Fin 4 → K k))
    (F : Module.End (K k) (Fin 4 → K k)) (hF : F*F = F)
    (hcomm : ∀ x, Commute F (ρ x)) :
    F = 0 ∨ F = 1 := by
  by_cases hz : F = 0
  · exact Or.inl hz
  right
  obtain ⟨w, hw⟩ : ∃ w, F w ≠ 0 := by
    by_contra H
    push Not at H
    apply hz
    apply LinearMap.ext
    intro w
    exact H w
  let v := F w
  have hv : F v = v := by
    exact LinearMap.congr_fun hF w
  let L : Q k →ₗ[K k] (Fin 4 → K k) :=
    { toFun := fun x => ρ x v
      map_add' := by intro x y; simp
      map_smul' := by intro r x; simp }
  have L_apply (x : Q k) : L x = ρ x v := rfl
  have hL : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change L x = 0 at hx
    by_contra h0
    obtain ⟨u, hu⟩ := division x h0
    have he : ρ (↑(u⁻¹) : Q k) (ρ x v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, ← hu, Units.inv_mul, map_one]
      rfl
    rw [← L_apply, hx, map_zero] at he
    exact hw he.symm
  have hdim : Module.finrank (K k) (Q k) = Module.finrank (K k) (Fin 4 → K k) := by
    rw [QuaternionAlgebra.finrank_eq_four]
    simp
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hL
  apply LinearMap.ext
  intro w'
  obtain ⟨x, rfl⟩ := hsurj w'
  rw [L_apply, ← Module.End.mul_apply, (hcomm x).eq, Module.End.mul_apply, hv]
  rfl

theorem family_indecomposable (t : Param k) : Indecomposable k (family t) := by
  intro F hcomm hF
  let E := matLin (R k)
  let EK := matLin (K k)
  let U := E.symm F
  let f := algebraMap (R k) (K k)
  let Uₖ := U.map f
  have U_idem : U * U = U := by
    simpa [U] using congrArg E.symm hF
  have Uₖ_idem : Uₖ * Uₖ = Uₖ := by
    simpa [Uₖ, Matrix.map_mul] using congrArg (fun M : Mat (R k) => M.map f) U_idem
  have H (x : Λ k) :
      Commute U ((familyBasis t).liftHom x) := by
    simpa [Commute, SemiconjBy, U, family, E] using congrArg E.symm (hcomm x)
  let Aₖ := f (a k)
  let Bₖ := f (b k)
  let hₖ := f (hRep t)
  let qₖ := f (line k t.val)
  let rₖ := f (rRep t)
  have HK : qₖ*rₖ = Bₖ+Aₖ*hₖ^2 := by
    simpa [map_mul, map_add, map_pow, Aₖ, Bₖ, hₖ, qₖ, rₖ] using congrArg f (rep_relation t)
  let B := repBasis Aₖ Bₖ hₖ qₖ rₖ HK
  have tI : Commute U (imat (a k)) := by simpa only [familyBasis, repBasis_i] using H (qi (a k) (b k))
  have tJ : Commute U (jmat (a k) (hRep t) (line k t.val) (rRep t)) := by
    simpa only [familyBasis, repBasis_j] using H (qj (a k) (b k))
  have hI : Commute Uₖ B.i := by
    simpa [Commute, SemiconjBy, Uₖ, Matrix.map_mul, map_imat, B, repBasis, Aₖ] using
      congrArg (fun M : Mat (R k) => M.map f) tI.eq
  have hJ : Commute Uₖ B.j := by
    simpa [Commute, SemiconjBy, Uₖ, Matrix.map_mul, map_jmat, B, repBasis, Aₖ, hₖ, qₖ, rₖ] using
      congrArg (fun M : Mat (R k) => M.map f) tJ.eq
  have hK : Commute Uₖ B.k := hI.mul_right hJ
  have h_all (x : Q k) : Commute Uₖ (B.liftHom x) := by
    simp only [QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift,
      Algebra.algebraMap_eq_smul_one]
    have helper {M : Mat (K k)} (n : K k) (hn : Commute Uₖ M) : Commute Uₖ (n • M) := by
      change Uₖ * (n • M) = (n • M) * Uₖ
      rw [Matrix.mul_smul, Matrix.smul_mul, hn.eq]
    exact (((helper _ (Commute.one_right _)).add_right (helper _ hI)).add_right
      (helper _ hJ)).add_right (helper _ hK)
  let ρ : Q k →ₐ[K k] Module.End (K k) (Fin 4 → K k) := EK.toAlgHom.comp B.liftHom
  have hUU : EK Uₖ * EK Uₖ = EK Uₖ := by rw [← map_mul, Uₖ_idem]
  have hC (x : Q k) : Commute (EK Uₖ) (ρ x) := (h_all x).map EK
  have inj : Function.Injective (fun M : Mat (R k) => M.map f) := by
    intro M N hMN
    apply Matrix.ext
    intro i j
    exact IsFractionRing.injective (R k) (K k) (congrFun (congrFun hMN i) j)
  rcases rank_one_idempotent ρ (EK Uₖ) hUU hC with H0 | H1
  · left
    have H00 : Uₖ = 0 := EK.injective (H0.trans (map_zero EK).symm)
    have H000 : U = 0 := inj (by simpa using H00)
    simpa [U] using congrArg E H000
  · right
    have H11 : Uₖ = 1 := EK.injective (H1.trans (map_one EK).symm)
    have H111 : U = 1 := inj (by simpa using H11)
    simpa [U] using congrArg E H111

end OMA.P_mo_83863_c3

namespace OMA.P_mo_83863_c3

open OMA.S_mo_83863_c3 PowerSeries Quaternion

variable {k : Type} [Field k]

theorem presentation :
    Algebra.adjoin (R k) ({i k, j k} : Set (Λ k)) = ⊤ ∧
      i k * i k = algebraMap (R k) (Λ k) (a k) ∧
      j k * j k = algebraMap (R k) (Λ k) (b k) ∧
      j k * i k = -(i k * j k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let B : QuaternionAlgebra.Basis (Λ k) (a k) 0 (b k) := .self (R k)
    have he : B.liftHom = AlgHom.id (R k) (Λ k) := by
      apply QuaternionAlgebra.hom_ext <;>
        simp [B, QuaternionAlgebra.Basis.lift, QuaternionAlgebra.algebraMap_eq]
    have h := QuaternionAlgebra.Basis.range_liftHom B
    have hrange : (AlgHom.id (R k) (Λ k)).range = ⊤ :=
      eq_top_iff.mpr (fun x _ => ⟨x, rfl⟩)
    rw [he, hrange] at h
    rw [h]
    apply le_antisymm
    · apply Algebra.adjoin_le_iff.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact Algebra.subset_adjoin (by change B.i ∈ _; simp)
      · exact Algebra.subset_adjoin (by change B.j ∈ _; simp)
    · apply Algebra.adjoin_le_iff.mpr
      have hi : B.i ∈ Algebra.adjoin (R k) ({i k, j k} : Set (Λ k)) :=
        Algebra.subset_adjoin (by change i k ∈ _; simp)
      have hj : B.j ∈ Algebra.adjoin (R k) ({i k, j k} : Set (Λ k)) :=
        Algebra.subset_adjoin (by change j k ∈ _; simp)
      have hk : B.k ∈ Algebra.adjoin (R k) ({i k, j k} : Set (Λ k)) :=
        B.i_mul_j ▸ Subalgebra.mul_mem _ hi hj
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact hk
  · ext <;> simp [i]
  · ext <;> simp [j]
  · ext <;> simp [i, j]

variable [CharZero k]

theorem center (x : Q k) : (∀ y : Q k, Commute x y) ↔
    ∃ z : K k, algebraMap (K k) (Q k) z = x := by
  constructor
  · intro h
    let f := algebraMap (R k) (K k)
    have ha : f (a k) ≠ 0 := fun hz => line_ne_zero (k := k) 1
      (IsFractionRing.injective (R k) (K k) (hz.trans (map_zero f).symm))
    let e : k →+* K k := f.comp (C.comp C)
    have he : Function.Injective e := e.injective
    have htwo : (2 : K k) ≠ 0 := by
      rw [← map_ofNat e, ← map_zero e]
      exact fun hh => two_ne_zero (he hh)
    have vanish {z : K k} (hz : z = -z) : z = 0 := by
      have hh : 2 * z = 0 := by linear_combination hz
      exact (mul_eq_zero.mp hh).resolve_left htwo
    have hI := h (qi (f (a k)) (f (b k)))
    have hJ := h (qj (f (a k)) (f (b k)))
    have h1 : x.imI = 0 := vanish (by
      have H := congrArg QuaternionAlgebra.imK hJ.eq
      simpa [qj] using H)
    have h2 : x.imJ = 0 := vanish (by
      have H := congrArg QuaternionAlgebra.imK hI.eq
      simpa [qi] using H.symm)
    have h3 : x.imK = 0 := by
      have H := congrArg QuaternionAlgebra.imJ hI.eq
      have HH : f (a k) * x.imK = -(f (a k) * x.imK) := by
        simpa [qi] using H.symm
      exact (mul_eq_zero.mp (vanish HH)).resolve_left ha
    refine ⟨x.re, ?_⟩
    ext <;> simp [h1, h2, h3]
  · rintro ⟨z, rfl⟩ y
    exact Algebra.commutes z y

private theorem nonsquare_residue {p x : R k} {t : k} (hp : Associated p (line k t))
    (hn : ¬ IsSquare (algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev t x))) :
    ¬ IsSquare (residue k p x) := by
  let P : Ideal (R k) := Ideal.span {p}
  have vanishes (r : R k) (hr : r ∈ P) : ev t r = 0 :=
    (ev_iff t r).2 (hp.dvd_iff_dvd_left.1 (Ideal.mem_span_singleton.1 hr))
  let F : R k ⧸ P →+* PowerSeries k := Ideal.Quotient.lift P (ev t) vanishes
  have hF : Function.Injective F := by
    apply (RingHom.injective_iff_ker_eq_bot F).2
    apply le_antisymm _ bot_le
    intro y hy
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hr : ev t r = 0 := by
      simpa [F, RingHom.mem_ker] using hy
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hp.dvd_iff_dvd_left.2 ((ev_iff t r).1 hr)
  let G : FractionRing (R k ⧸ P) →+* FractionRing (PowerSeries k) :=
    IsFractionRing.map hF
  intro hs
  apply hn
  have H := hs.map G
  have he : G (residue k p x) = algebraMap (PowerSeries k) (FractionRing (PowerSeries k)) (ev t x) := by
    change G (algebraMap _ _ (Ideal.Quotient.mk P x)) = _
    change IsFractionRing.map hF (algebraMap (R k ⧸ P) (FractionRing (R k ⧸ P))
      (Ideal.Quotient.mk P x)) = _
    rw [IsFractionRing.map, IsLocalization.map_eq]
    rfl
  rwa [he] at H

theorem ramification_exact [IsAlgClosed k] :
    Squarefree (a k * b k) ∧ ∀ p : R k, Prime p →
      (RamifiedAt k p ↔ p ∣ v k^4 - u k^4) := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (n := 2) (by decide)
  have hsf : Squarefree (a k * b k) := by
    rw [ab_product hζ]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro s _ t _ hst
      exact (line_prime (roots ζ s)).irreducible.isRelPrime_iff_not_dvd.mpr
        (line_not_dvd (fun h => hst (roots_inj hζ h)))
    · intro s _
      exact (line_prime _).irreducible.squarefree
  refine ⟨hsf, fun p hp => ?_⟩
  rw [← ab_curve]
  constructor
  · rintro (⟨ha, _, _, _⟩ | ⟨hb, _, _, _⟩)
    · exact dvd_mul_of_dvd_left ha _
    · exact dvd_mul_of_dvd_right hb _
  · intro hd
    have no_square : ¬ p ^ 2 ∣ a k * b k := fun H =>
      hp.not_isUnit (hsf p (by simpa [sq] using H))
    have only_one : ¬ (p ∣ a k ∧ p ∣ b k) := by
      rintro ⟨ha, hb⟩
      exact no_square (by simpa [sq] using mul_dvd_mul ha hb)
    rw [ab_product hζ] at hd
    obtain ⟨n, _, hn⟩ := (hp.dvd_finsetProd_iff (fun n => line k (roots ζ n))).1 hd
    have hass : Associated p (line k (roots ζ n)) :=
      hp.irreducible.associated_of_dvd (line_prime _).irreducible hn
    by_cases h0 : n = 0
    · subst n
      have ha : p ∣ a k := hn
      exact Or.inl ⟨ha, fun H => no_square (dvd_mul_of_dvd_left H _),
        fun H => only_one ⟨ha,H⟩, nonsquare_residue hass nonsquare_b⟩
    · have na : ¬ p ∣ a k :=
        fun H => line_not_dvd (fun he => h0 (roots_inj hζ he)) (hass.dvd_iff_dvd_left.1 H)
      have hb : p ∣ b k := (hp.dvd_or_dvd (by rwa [ab_product hζ])).resolve_left na
      exact Or.inr ⟨hb, fun H => no_square (dvd_mul_of_dvd_right H _), na,
        nonsquare_residue hass (nonsquare_a (fun he => h0 (roots_inj hζ he)))⟩

end OMA.P_mo_83863_c3

theorem OMA.solution : type_of% @OMA.S_mo_83863_c3.main := by
  intro k _ _ _
  exact ⟨OMA.P_mo_83863_c3.presentation,
    ⟨OMA.P_mo_83863_c3.incl_inj, OMA.P_mo_83863_c3.center,
      OMA.P_mo_83863_c3.division, OMA.P_mo_83863_c3.incl_integral,
      OMA.P_mo_83863_c3.maximality⟩,
    OMA.P_mo_83863_c3.ramification, OMA.P_mo_83863_c3.ramification_exact,
    ⟨OMA.P_mo_83863_c3.family, OMA.P_mo_83863_c3.family_indecomposable,
      OMA.P_mo_83863_c3.family_inj⟩⟩
