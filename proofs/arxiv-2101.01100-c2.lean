import OMAStatements.S_arxiv_2101_01100_c2

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_2101_01100_c2

namespace BarycenterReduction

variable {k d : ℕ}

/- 每个顶点给出一对互为相反数的向量。每条边占一个坐标。 -/
def entry : Letter → ℚ
  | .src => 1
  | .dst => -1
  | _ => 0

def valAt (a : Letter) (j : Fin 2) : ℚ :=
  if j = 0 then entry a else -entry a

def instanceOf (G : Graph k d) : Data k d 2 where
  mass _ _ := 1 / 2
  x i j e := valAt (G.cell i e) j
  nonneg _ _ := by norm_num
  total _ := by norm_num [Fin.sum_univ_two]

theorem small (G : Graph k d) : (instanceOf G).bounded 2 := by
  constructor
  · intro i j
    change fits 2 (1 / 2)
    norm_num [fits, one_div, Rat.num_inv, Rat.den_inv]
  · intro i j e
    change fits 2 (valAt (G.cell i e) j)
    cases G.cell i e <;> fin_cases j <;> unfold fits <;> decide

def point (G : Graph k d) (i : Fin k) (j : Fin 2) : Point d :=
  fun e => (instanceOf G).x i j e

def pick (b : Bool) : Fin 2 := if b then 0 else 1

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem opposite (G : Graph k d) (i : Fin k) (b : Bool) :
    point G i (pick (!b)) = -point G i (pick b) := by
  funext e
  cases b <;> simp [point, instanceOf, valAt, pick]

theorem coord (G : Graph k d) (i : Fin k) (b : Bool) (e : Fin d) :
    point G i (pick b) e =
      (if i = G.u e then sign b else 0) - (if i = G.v e then sign b else 0) := by
  by_cases hu : i = G.u e
  · subst i
    cases b <;> simp [point, instanceOf, valAt, Graph.cell, entry, pick, sign, G.ne e]
  · by_cases hv : i = G.v e <;> cases b <;>
      simp [point, instanceOf, valAt, Graph.cell, entry, pick, sign, hu, hv, (G.ne e).symm]

theorem coord_sq (G : Graph k d) (i : Fin k) (b : Bool) (e : Fin d) :
    (point G i (pick b) e) ^ 2 =
      (if i = G.u e then 1 else 0) + (if i = G.v e then 1 else 0) := by
  rw [coord]
  by_cases hu : i = G.u e
  · subst i
    cases b <;> norm_num [sign, G.ne e]
  · by_cases hv : i = G.v e <;> cases b <;> norm_num [sign, hu, hv, (G.ne e).symm]

noncomputable def center (G : Graph k d) (s : Fin k → Bool) : Point d :=
  fun e => (sign (s (G.u e)) - sign (s (G.v e))) / (k : ℝ)

noncomputable def energy (G : Graph k d) (s : Fin k → Bool) (y : Point d) : ℝ :=
  ∑ i, sqDist (point G i (pick (s i))) y

/-- 在坐标 e 上配方，割边使常数项降低 4/k。 -/
theorem edge_identity (hk : 0 < k) (G : Graph k d) (s : Fin k → Bool) (y : Point d)
    (e : Fin d) :
    (∑ i, (point G i (pick (s i)) e - y e) ^ 2) =
      2 - 4 * ((if s (G.u e) = s (G.v e) then 0 else 1 : ℕ) : ℝ) / (k : ℝ) +
        (k : ℝ) * (y e - center G s e) ^ 2 := by
  have hsq : (∑ i, point G i (pick (s i)) e ^ 2) = 2 := by
    simp_rw [coord_sq]
    norm_num [Finset.sum_add_distrib]
  have hsum : (∑ i, point G i (pick (s i)) e) =
      sign (s (G.u e)) - sign (s (G.v e)) := by
    simp_rw [coord]
    simp [Finset.sum_sub_distrib]
  have hcut : (sign (s (G.u e)) - sign (s (G.v e))) ^ 2 =
      4 * ((if s (G.u e) = s (G.v e) then 0 else 1 : ℕ) : ℝ) := by
    cases s (G.u e) <;> cases s (G.v e) <;> norm_num [sign]
  have hkr : (k : ℝ) ≠ 0 := by positivity
  calc
    _ = (∑ i, point G i (pick (s i)) e ^ 2) -
          2 * (∑ i, point G i (pick (s i)) e) * y e + (k : ℝ) * y e ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
        rw [hsq, hsum, ← hcut]
        unfold center
        field_simp
        ring

theorem variance (hk : 0 < k) (G : Graph k d) (s : Fin k → Bool) (y : Point d) :
    energy G s y = (d : ℝ) * 2 - 4 * (G.cut s : ℝ) / (k : ℝ) +
      (k : ℝ) * sqDist y (center G s) := by
  unfold energy sqDist
  rw [Finset.sum_comm]
  simp_rw [edge_identity hk]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold Graph.cut
  rw [Nat.cast_sum]

noncomputable def bound (G : Graph k d) : ℝ :=
  (d : ℝ) * 2 - 4 * (G.opt : ℝ) / (k : ℝ)

theorem dist_nonneg (x y : Point d) : 0 ≤ sqDist x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lower (hk : 0 < k) (G : Graph k d) (s : Fin k → Bool) (y : Point d) :
    bound G ≤ energy G s y := by
  have hc : G.cut s ≤ G.opt := Finset.le_sup (f := G.cut) (Finset.mem_univ s)
  rw [variance hk]
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (dist_nonneg _ _)))
  unfold bound
  gcongr

theorem best (hk : 0 < k) (G : Graph k d) :
    ∃ s : Fin k → Bool, energy G s (center G s) = bound G := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty G.cut
  refine ⟨s, ?_⟩
  rw [variance hk]
  simp [bound, Graph.opt, hs, sqDist]

theorem bound_nonneg (hk : 0 < k) (G : Graph k d) : 0 ≤ bound G := by
  obtain ⟨s, hs⟩ := best hk G
  rw [← hs]
  exact Finset.sum_nonneg fun _ _ => dist_nonneg _ _

/- 下界先在每个 y 处选择较近的原子，再对所有行的共同边际积分。 -/
noncomputable def fee (G : Graph k d) (i : Fin k) (j : Fin 2) (y : Point d) : ℝ≥0∞ :=
  ENNReal.ofReal (sqDist (point G i j) y)

noncomputable def cheap (G : Graph k d) (i : Fin k) (y : Point d) : ℝ≥0∞ :=
  min (fee G i 0 y) (fee G i 1 y)

theorem cheap_measurable (G : Graph k d) (i : Fin k) : Measurable (cheap G i) := by
  unfold cheap fee sqDist
  fun_prop

theorem energy_fee (G : Graph k d) (s : Fin k → Bool) (y : Point d) :
    ENNReal.ofReal (energy G s y) = ∑ i, fee G i (pick (s i)) y := by
  unfold energy fee
  exact ENNReal.ofReal_sum_of_nonneg fun _ _ => dist_nonneg _ _

theorem pointwise (hk : 0 < k) (G : Graph k d) (y : Point d) :
    ENNReal.ofReal (bound G) ≤ ∑ i, cheap G i y := by
  classical
  let s : Fin k → Bool := fun i => decide (fee G i 0 y ≤ fee G i 1 y)
  refine (ENNReal.ofReal_le_ofReal (lower hk G s y)).trans ?_
  rw [energy_fee]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : fee G i 0 y ≤ fee G i 1 y
  · simp [cheap, pick, s, h]
  · simp [cheap, pick, s, h, min_eq_right (le_of_not_ge h)]

theorem lower_cost (hk : 0 < k) (G : Graph k d) (c : ℝ≥0∞)
    (hc : c ∈ (instanceOf G).costs) : ENNReal.ofReal (bound G) ≤ c := by
  obtain ⟨ν, π, hν, _, hπ, rfl⟩ := hc
  calc
    _ = ∫⁻ _y : Point d, ENNReal.ofReal (bound G) ∂ν := by
        rw [lintegral_const, hν, mul_one]
    _ ≤ ∫⁻ y, ∑ i, cheap G i y ∂ν := lintegral_mono (pointwise hk G)
    _ = ∑ i, ∫⁻ y, cheap G i y ∂ν :=
      lintegral_finsetSum _ (fun i _ => cheap_measurable G i)
    _ ≤ ∑ i, ∑ j, ∫⁻ y, fee G i j y ∂(π i j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← hπ i, Fin.sum_univ_two, lintegral_add_measure, Fin.sum_univ_two]
        exact add_le_add (lintegral_mono fun _ => min_le_left _ _)
          (lintegral_mono fun _ => min_le_right _ _)

/- 上界把割和补割各赋一半质量，两个对应的质心互为相反数。 -/
noncomputable def half : ℝ≥0∞ := ENNReal.ofReal (1 / 2)

theorem halves : half + half = 1 := by
  unfold half
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

noncomputable def atom (y : Point d) : Measure (Point d) :=
  half • Measure.dirac y

theorem atom_mass (y : Point d) : atom y Set.univ = half := by
  simp [atom, Measure.smul_apply]

noncomputable def send (b : Bool) (y : Point d) (j : Fin 2) : Measure (Point d) :=
  if j = pick b then atom y else atom (-y)

theorem row_sum (b : Bool) (y : Point d) :
    ∑ j, send b y j = atom y + atom (-y) := by
  cases b <;> simp [Fin.sum_univ_two, send, pick, add_comm]

theorem flip_fee (G : Graph k d) (i : Fin k) (b : Bool) (y : Point d) :
    fee G i (pick (!b)) (-y) = fee G i (pick b) y := by
  unfold fee
  rw [opposite]
  congr 1
  unfold sqDist
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Pi.neg_apply]
  ring

theorem row_cost (G : Graph k d) (i : Fin k) (b : Bool) (y : Point d) :
    (∑ j, ∫⁻ z, fee G i j z ∂(send b y j)) = fee G i (pick b) y := by
  have h := flip_fee G i b y
  have hadd (a : ℝ≥0∞) : half * a + half * a = a := by
    rw [← add_mul, halves, one_mul]
  cases b <;> simp [pick] at h ⊢ <;>
    simp [send, pick, atom, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, h, hadd]

theorem attain (hk : 0 < k) (G : Graph k d) :
    ENNReal.ofReal (bound G) ∈ (instanceOf G).costs := by
  obtain ⟨s, hs⟩ := best hk G
  let y := center G s
  refine ⟨atom y + atom (-y), fun i => send (s i) y, ?_, ?_, fun i => row_sum (s i) y, ?_⟩
  · rw [Measure.add_apply, atom_mass, atom_mass, halves]
  · intro i j
    by_cases hj : j = pick (s i) <;> simp [send, hj, atom_mass, instanceOf, half]
  · rw [← hs, energy_fee]
    exact Finset.sum_congr rfl fun i _ => (row_cost G i (s i) y).symm

theorem value_formula (hk : 0 < k) (G : Graph k d) :
    (instanceOf G).value = bound G / (k : ℝ) := by
  have h : sInf (instanceOf G).costs = ENNReal.ofReal (bound G) :=
    le_antisymm (sInf_le (attain hk G)) (le_sInf (lower_cost hk G))
  unfold Data.value
  rw [h, ENNReal.toReal_ofReal (bound_nonneg hk G)]

/- 固定的逐字母替换产生完整的有理输入，不需要在机器外求解任何图问题。 -/
def pairCode (a : Letter) : List Bool :=
  (List.finRange 2).flatMap (fun j => ratCode (valAt a j))

def expand : Letter → List Bool
  | .tick => [true]
  | .endRows => [false]
  | .endCols => [false] ++ unary 2
  | .row => (List.finRange 2).flatMap (fun _ => ratCode (1 / 2))
  | .src => pairCode .src
  | .dst => pairCode .dst
  | .blank => pairCode .blank

theorem ticks (m : ℕ) : (List.replicate m Letter.tick).flatMap expand =
    List.replicate m true := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.replicate_succ, List.flatMap_cons, expand, ih, List.cons_append,
      List.nil_append]

theorem expand_cell (G : Graph k d) (i : Fin k) (e : Fin d) :
    expand (G.cell i e) = pairCode (G.cell i e) := by
  unfold Graph.cell
  split
  · rfl
  · split <;> rfl

theorem expand_code (G : Graph k d) :
    G.code.flatMap expand = (instanceOf G).code := by
  simp only [Graph.code, Data.code, List.flatMap_append, List.flatMap_assoc, List.flatMap_map,
    List.flatMap_cons, List.flatMap_nil, ticks, expand_cell, List.append_nil, List.append_assoc]
  simp only [expand, instanceOf, pairCode, unary, List.append_assoc]

/-- 从最优值 v 读出 k(2d-kv)/4。 -/
def recover {w : ℕ} (a : Expr w) : Expr w :=
  .div (.mul .rows (.sub (.mul .cols (.const 2)) (.mul .rows a))) (.const 4)

def convertMachine (M : Machine Bool) : Machine Letter where
  w := M.w
  states := M.states
  start := M.start
  load i a := (expand a).flatMap (M.load i)
  step := M.step
  out := recover M.out

/-- 转换后的机器和原机器在每一次转移后的状态及所有工作栈均相同。 -/
theorem same_run (M : Machine Bool) (G : Graph k d) (t : ℕ) :
    (convertMachine M).run G.code t = M.run (instanceOf G).code t := by
  rw [← expand_code]
  unfold Machine.run
  simp only [List.flatMap_assoc]
  rfl

theorem solve_cut (hk : 0 < k) (M : Machine Bool) (G : Graph k d) (t : ℕ)
    (h : M.returns k d (instanceOf G).code t (instanceOf G).value) :
    (convertMachine M).returns k d G.code t G.opt := by
  simp only [Machine.returns, same_run] at h ⊢
  refine ⟨h.1, ?_⟩
  change (↑((k : ℚ) * ((d : ℚ) * 2 - (k : ℚ) * M.out.eval k d
    (M.run (instanceOf G).code t).2) / 4) : ℝ) = (G.opt : ℝ)
  push_cast
  rw [h.2, value_formula hk]
  unfold bound
  have hkr : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end BarycenterReduction

open BarycenterReduction

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_01100_c2.main := by
  rintro hcut ⟨M, p, hM⟩
  apply hcut
  refine ⟨convertMachine M, p.comp (Polynomial.X + Polynomial.C 4), ?_⟩
  intro k d hk hd G
  obtain ⟨t, ht, h⟩ := hM k d 2 2 hk hd (by decide) (instanceOf G) (small G)
  refine ⟨t, ?_, solve_cut hk M G t h⟩
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  simpa only [Nat.add_assoc] using ht
