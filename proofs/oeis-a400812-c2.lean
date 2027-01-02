import OMAStatements.S_oeis_a400812_c2

/-!
# 星形三元组的联合计数

参考 OMA A400813（@darylmartis）和 A400814（@ShadowAlzazel）的有限状态方法。
这里从九张替换图生成局部构型表，按维数及标记排序。表中各行的次序和重数
逐一与声明中的细分相核对。表只在证明中使用。
把两类一起计数时，五阶递推在某些局部构型上起初不成立，但误差经两次
细分即为零。在此之前 Delta 面上的误差也为零。
-/

namespace OMA.SpectreTotal
open OMA.S_oeis_a400812_c2

private abbrev Idx := Fin 105
private abbrev Counts := Idx → ℤ

private def catalogue : Vector Cell 105 := #v[
  .face .D,
  .face .F,
  .face .G,
  .face .J,
  .face .L,
  .face .P,
  .face .S,
  .face .X,
  .face .Y,
  .edge (.D,0) (.S,1),
  .edge (.D,1) (.G,3),
  .edge (.D,2) (.P,0),
  .edge (.D,2) (.X,0),
  .edge (.D,2) (.Y,0),
  .edge (.D,3) (.F,4),
  .edge (.D,3) (.X,2),
  .edge (.D,3) (.Y,4),
  .edge (.D,4) (.G,1),
  .edge (.D,4) (.P,1),
  .edge (.D,4) (.X,1),
  .edge (.D,4) (.Y,1),
  .edge (.D,5) (.F,1),
  .edge (.D,5) (.J,1),
  .edge (.F,0) (.G,5),
  .edge (.F,0) (.S,2),
  .edge (.F,1) (.S,5),
  .edge (.F,2) (.P,0),
  .edge (.F,2) (.X,0),
  .edge (.F,2) (.Y,0),
  .edge (.F,3) (.F,4),
  .edge (.F,3) (.X,2),
  .edge (.F,4) (.S,3),
  .edge (.F,5) (.J,5),
  .edge (.F,5) (.X,5),
  .edge (.F,5) (.Y,5),
  .edge (.G,0) (.J,2),
  .edge (.G,0) (.J,4),
  .edge (.G,0) (.X,4),
  .edge (.G,1) (.L,4),
  .edge (.G,1) (.P,4),
  .edge (.G,2) (.P,1),
  .edge (.G,2) (.X,1),
  .edge (.G,2) (.Y,1),
  .edge (.G,4) (.S,0),
  .edge (.G,5) (.L,0),
  .edge (.J,0) (.S,2),
  .edge (.J,3) (.L,5),
  .edge (.L,1) (.S,5),
  .edge (.L,2) (.P,0),
  .edge (.L,3) (.X,2),
  .edge (.P,1) (.S,4),
  .edge (.P,2) (.P,3),
  .edge (.P,2) (.Y,3),
  .edge (.P,3) (.Y,2),
  .edge (.P,5) (.X,3),
  .edge (.S,3) (.Y,4),
  .edge (.S,4) (.X,1),
  .edge (.S,4) (.Y,1),
  .edge (.Y,2) (.Y,3),
  .edge (.Y,5) (.Y,5),
  .vertex [(.D,0), (.F,1), (.S,2)],
  .vertex [(.D,0), (.J,1), (.S,2)],
  .vertex [(.D,1), (.G,4), (.S,1)],
  .vertex [(.D,2), (.G,3), (.P,1)],
  .vertex [(.D,2), (.G,3), (.X,1)],
  .vertex [(.D,2), (.G,3), (.Y,1)],
  .vertex [(.D,3), (.F,5), (.X,0)],
  .vertex [(.D,3), (.F,5), (.Y,0)],
  .vertex [(.D,3), (.P,0), (.X,3)],
  .vertex [(.D,3), (.Y,0), (.Y,5)],
  .vertex [(.D,4), (.F,4), (.X,2)],
  .vertex [(.D,4), (.G,2), (.X,2)],
  .vertex [(.D,4), (.P,2), (.Y,4)],
  .vertex [(.D,4), (.Y,2), (.Y,4)],
  .vertex [(.D,5), (.F,2), (.P,1)],
  .vertex [(.D,5), (.F,2), (.X,1)],
  .vertex [(.D,5), (.F,2), (.Y,1)],
  .vertex [(.D,5), (.G,1), (.J,2)],
  .vertex [(.F,0), (.G,0), (.J,5)],
  .vertex [(.F,0), (.G,0), (.X,5)],
  .vertex [(.F,0), (.S,3), (.Y,5)],
  .vertex [(.F,1), (.G,5), (.S,0)],
  .vertex [(.F,2), (.P,1), (.S,5)],
  .vertex [(.F,2), (.S,5), (.X,1)],
  .vertex [(.F,2), (.S,5), (.Y,1)],
  .vertex [(.F,3), (.F,5), (.X,0)],
  .vertex [(.F,3), (.F,5), (.Y,0)],
  .vertex [(.F,3), (.P,0), (.X,3)],
  .vertex [(.F,4), (.F,4), (.F,4)],
  .vertex [(.F,4), (.S,4), (.X,2)],
  .vertex [(.F,5), (.J,0), (.S,3)],
  .vertex [(.G,0), (.J,3), (.L,0)],
  .vertex [(.G,1), (.J,4), (.L,5)],
  .vertex [(.G,1), (.P,5), (.X,4)],
  .vertex [(.G,2), (.L,4), (.X,2)],
  .vertex [(.G,2), (.P,2), (.P,4)],
  .vertex [(.G,2), (.P,4), (.Y,2)],
  .vertex [(.G,5), (.L,1), (.S,0)],
  .vertex [(.L,2), (.P,1), (.S,5)],
  .vertex [(.L,3), (.P,0), (.X,3)],
  .vertex [(.P,2), (.S,4), (.Y,4)],
  .vertex [(.P,3), (.P,3), (.Y,3)],
  .vertex [(.P,3), (.Y,3), (.Y,3)],
  .vertex [(.S,4), (.Y,2), (.Y,4)],
  .vertex [(.Y,3), (.Y,3), (.Y,3)]]

private def rows : Vector (List Idx) 105 := #v[
  [1,5,2,6,7,0,1,7,23,25,26,50,41,10,43,9,24,12,19,21,27,81,82,64,62,60,75],
  [1,5,2,6,8,0,1,8,23,25,26,50,42,10,43,9,24,13,20,21,28,81,82,65,62,60,76],
  [1,7,2,6,5,0,3,23,25,27,56,40,10,43,9,45,11,22,81,83,63,62,61],
  [1,5,2,6,8,0,1,5,23,25,26,50,42,10,43,9,24,13,18,21,26,81,82,65,62,60,74],
  [1,5,2,6,8,0,1,7,23,25,26,50,42,10,43,9,24,13,19,21,27,81,82,65,62,60,75],
  [1,8,2,6,8,0,1,7,23,25,28,57,42,10,43,9,24,13,19,21,27,81,84,65,62,60,75],
  [4,5,2,6,7,0,1,7,44,47,48,50,41,10,43,9,24,12,19,21,27,97,98,64,62,60,75],
  [1,8,2,6,8,0,1,5,23,25,28,57,42,10,43,9,24,13,18,21,26,81,84,65,62,60,74],
  [1,8,2,6,8,0,1,8,23,25,28,57,42,10,43,9,24,13,20,21,28,81,84,65,62,60,76],
  [54,49,38,99,94],
  [36,32,31,30,54,78,90,89,87],
  [39,53,96],
  [39,53,96],
  [39,53,96],
  [52,55,34,29,100,80,86],
  [52,55,34,29,100,80,86],
  [52,55,34,29,100,80,86],
  [29,33,37,85,79],
  [29,33,37,85,79],
  [29,33,37,85,79],
  [29,33,37,85,79],
  [54,30,14,33,37,87,70,66,79],
  [54,30,14,33,37,87,70,66,79],
  [53,39,96],
  [53,39,96],
  [37,33,14,30,54,79,66,70,87],
  [39,53,96],
  [39,53,96],
  [39,53,96],
  [52,55,34,29,100,80,86],
  [52,55,34,29,100,80,86],
  [29,34,55,52,86,80,100],
  [58,16,59,16,52,73,69,69,72],
  [58,16,59,16,52,73,69,69,72],
  [58,16,59,16,58,73,69,69,73],
  [51,39,95],
  [51,39,95],
  [51,39,95],
  [37,33,29,79,85],
  [37,33,29,79,85],
  [29,33,37,85,79],
  [29,33,37,85,79],
  [29,33,37,85,79],
  [46,35,17,15,54,91,77,71,68],
  [39,53,96],
  [53,39,96],
  [52,55,34,14,30,54,100,80,67,70,87],
  [37,33,14,30,54,79,66,70,87],
  [39,53,96],
  [52,55,34,29,100,80,86],
  [37,33,29,79,85],
  [29,34,55,58,86,80,103],
  [29,34,55,58,86,80,103],
  [58,55,34,29,103,80,86],
  [54,30,14,34,55,58,87,70,67,80,103],
  [52,55,34,29,100,80,86],
  [29,33,37,85,79],
  [29,33,37,85,79],
  [29,34,55,58,86,80,103],
  [58,16,59,16,58,73,69,69,73],
  [93],
  [93],
  [92],
  [93],
  [93],
  [93],
  [102],
  [102],
  [102],
  [102],
  [88],
  [88],
  [88],
  [88],
  [93],
  [93],
  [93],
  [93],
  [101],
  [101],
  [102],
  [93],
  [93],
  [93],
  [93],
  [102],
  [102],
  [102],
  [88],
  [88],
  [102],
  [101],
  [93],
  [93],
  [88],
  [88],
  [88],
  [93],
  [93],
  [102],
  [88],
  [104],
  [104],
  [88],
  [104]]

private def samples : Vector (Vector ℤ 105) 6 := #v[
  #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1],
  #v[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,0,0,0,
    0,1,1,1,1,1,1,1,0,0,1,1,1,0,0,1,1,1,1,1,1],
  #v[0,0,0,0,0,0,0,0,0,2,4,1,1,1,3,3,3,2,2,2,2,
    4,4,1,1,4,1,1,1,3,3,3,4,4,4,1,1,1,2,2,2,2,
    2,3,1,1,5,4,1,3,2,3,3,3,5,3,2,2,3,4,0,0,0,
    0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,0,0,0,
    0,1,1,1,1,1,1,1,0,0,1,1,1,0,0,1,1,1,1,1,1],
  #v[28,28,25,28,28,28,28,28,28,12,20,6,6,6,16,16,16,10,10,10,10,
    20,20,6,6,20,6,6,6,16,16,16,20,20,20,6,6,6,10,10,10,10,
    10,19,6,6,26,20,6,16,10,16,16,16,26,16,10,10,16,20,0,0,0,
    0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,0,0,0,
    0,1,1,1,1,1,1,1,0,0,1,1,1,0,0,1,1,1,1,1,1],
  #v[372,372,328,372,372,372,372,372,372,54,88,27,27,27,71,71,71,44,44,44,44,
    88,88,27,27,88,27,27,27,71,71,71,88,88,88,27,27,27,44,44,44,44,
    44,87,27,27,115,88,27,71,44,71,71,71,115,71,44,44,71,88,0,0,0,
    0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,0,0,0,
    0,1,1,1,1,1,1,1,0,0,1,1,1,0,0,1,1,1,1,1,1],
  #v[3604,3604,3161,3604,3604,3604,3604,3604,3604,232,376,116,116,116,304,304,304,188,188,188,188,
    376,376,116,116,376,116,116,116,304,304,304,376,376,376,116,116,116,188,188,188,188,
    188,375,116,116,492,376,116,304,188,304,304,304,492,304,188,188,304,376,0,0,0,
    0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,1,1,1,0,0,0,
    0,1,1,1,1,1,1,1,0,0,1,1,1,0,0,1,1,1,1,1,1]]

private def firstError : Vector ℤ 105 :=
  #v[0,0,-3,0,0,0,0,0,0,2,0,1,1,1,1,1,1,0,0,0,0,
    0,0,1,1,0,1,1,1,1,1,1,0,0,0,1,1,1,0,0,0,0,
    0,-4,1,1,1,0,1,1,0,1,1,1,1,1,0,0,1,0,0,0,0,
    0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,0,0,0,0,-1,-1,-1,0,0,0,
    0,-1,-1,-1,0,-1,-1,-1,0,0,-1,-1,-1,0,0,-1,-1,0,0,-1,0]

/- 再细分一次，误差只剩下以下两个分量。
2 .face .G -1
43 .edge (.G,4) (.S,0) 1
-/
private def secondError (i : Idx) : ℤ :=
  (if i = 2 then -1 else 0) + (if i = 43 then 1 else 0)

private def state (i : Idx) : Cell := catalogue.get i
private def profile (j : Fin 6) : Counts := (samples.get j).get
private def advance (u : Counts) (i : Idx) : ℤ := ((rows.get i).map u).sum

private def count (n : ℕ) (i : Idx) : ℤ := (cells n (state i)).countP star

private def fits : Cell → Bool
  | .edge a b =>
    (path (patch a.1) a.2).length == (path (patch b.1) b.2).length
  | .vertex ss => ss.length == 3
  | .face _ => true

/- 核对每条可达边两侧子边数一致，且每个可达顶点有三个扇区。
   比较的是完整的子胞腔列表，包含重复项。 -/
set_option maxRecDepth 10000 in
private theorem checkSubdivision : ∀ i : Idx,
    fits (state i) = true ∧ subdivide (state i) = (rows.get i).map state := by
  decide +kernel

private theorem count_step (n : ℕ) : count (n+1) = advance (count n) := by
  funext i
  change (((((subdivide (state i)).flatMap (cells n)).countP star : ℕ) : ℤ)) = _
  rw [(checkSubdivision i).2]
  unfold advance
  generalize rows.get i = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.countP_append, Nat.cast_add,
      List.sum_cons, ih]
    rfl

set_option maxRecDepth 10000 in
private theorem seed : count 0 = profile 0 := by
  funext i
  exact (by decide +kernel : ∀ j : Idx, count 0 j = profile 0 j) i

set_option maxRecDepth 10000 in
private theorem checkRows : ∀ j : Fin 5, ∀ i : Idx,
    advance (profile j.castSucc) i = profile j.succ i := by
  decide +kernel

private theorem small : ∀ j : Fin 6, count j.val = profile j := by
  intro j
  induction j using Fin.induction with
  | zero => exact seed
  | succ j ih =>
    change count (j.val + 1) = _
    rw [count_step]
    exact (congrArg advance ih).trans (funext (checkRows j))

private def defect (b₀ b₁ b₂ b₃ b₄ b₅ : Counts) (i : Idx) : ℤ :=
  b₅ i - 13 * b₄ i + 44 * b₃ i - 28 * b₂ i - 5 * b₁ i + b₀ i

private def errorAt (n : ℕ) :=
  defect (count n) (count (n+1)) (count (n+2)) (count (n+3)) (count (n+4)) (count (n+5))

private theorem linearity (b c d e f g : Counts) :
    advance (defect b c d e f g) =
      defect (advance b) (advance c) (advance d) (advance e) (advance f) (advance g) := by
  funext i
  unfold defect advance
  generalize rows.get i = l
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem error_step (n : ℕ) : errorAt (n+1) = advance (errorAt n) := by
  unfold errorAt
  rw [linearity, ← count_step, ← count_step, ← count_step, ← count_step,
    ← count_step, ← count_step]

set_option maxRecDepth 10000 in
private theorem checkError : ∀ i : Idx,
    defect (profile 0) (profile 1) (profile 2) (profile 3) (profile 4) (profile 5) i =
      firstError.get i ∧
    advance firstError.get i = secondError i ∧ advance secondError i = 0 := by
  decide +kernel

private theorem error_zero : errorAt 0 = firstError.get := by
  unfold errorAt
  have h0 : count 0 = profile 0 := small 0
  have h1 : count 1 = profile 1 := small 1
  have h2 : count 2 = profile 2 := small 2
  have h3 : count 3 = profile 3 := small 3
  have h4 : count 4 = profile 4 := small 4
  have h5 : count 5 = profile 5 := small 5
  simp only [Nat.zero_add, h0, h1, h2, h3, h4, h5]
  exact funext fun i => (checkError i).1

private theorem error_one : errorAt 1 = secondError := by
  rw [error_step 0, error_zero]
  exact funext fun i => (checkError i).2.1

private theorem vanishes (n : ℕ) : errorAt (n+2) = 0 := by
  induction n with
  | zero =>
    rw [error_step 1, error_one]
    exact funext fun i => (checkError i).2.2
  | succ n ih =>
    rw [show n+1+2 = n+2+1 by omega, error_step, ih]
    funext i
    unfold advance
    generalize rows.get i = l
    induction l with
    | nil => rfl
    | cons j l ih => simp only [List.map_cons, List.sum_cons, Pi.zero_apply, zero_add, ih]

theorem recurrence (n : ℕ) :
    a (n+5) = 13 * a (n+4) - 44 * a (n+3) + 28 * a (n+2) + 5 * a (n+1) - a n := by
  have h : errorAt n 0 = 0 := by
    match n with
    | 0 => rw [error_zero]; decide +kernel
    | 1 => rw [error_one]; decide +kernel
    | k+2 => rw [vanishes]; rfl
  have root (m : ℕ) : count m 0 = a m := rfl
  simp only [errorAt, defect, root] at h
  linear_combination h

theorem initial : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 28 ∧ a 4 = 372 ∧ a 5 = 3604 := by
  have h (j : Fin 6) : a j.val = profile j 0 := congrFun (small j) 0
  exact ⟨(h 0).trans (by decide +kernel), (h 1).trans (by decide +kernel),
    (h 2).trans (by decide +kernel), (h 3).trans (by decide +kernel),
    (h 4).trans (by decide +kernel), (h 5).trans (by decide +kernel)⟩

end OMA.SpectreTotal

namespace OMA.SpectreTotal
open OMA.S_oeis_a400812_c2 PowerSeries

theorem at_index (n : ℕ) (hn : 5 ≤ n) :
    a n = 13 * a (n-1) - 44 * a (n-2) + 28 * a (n-3) + 5 * a (n-4) - a (n-5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n-5, by omega⟩
  simpa using recurrence m

/- 比较整数形式幂级数的各次系数。 -/
private theorem generating (f : ℕ → ℤ)
    (h0 : f 0 = 0) (h1 : f 1 = 0) (h2 : f 2 = 0) (h3 : f 3 = 28) (h4 : f 4 = 372)
    (h : ∀ n : ℕ, 5 ≤ n →
        f n = 13 * f (n-1) - 44 * f (n-2) + 28 * f (n-3) + 5 * f (n-4) - f (n-5)) :
    PowerSeries.mk f * ((1-X) * (1-8*X+X^2) * (1-4*X-X^2)) = 4 * X^3 * (7+2*X) := by
  let F := PowerSeries.mk f
  have expand :
      F * ((1-X) * (1-8*X+X^2) * (1-4*X-X^2)) =
        F - C (13 : ℤ) * (X^1 * F) + C (44 : ℤ) * (X^2 * F) -
          C (28 : ℤ) * (X^3 * F) - C (5 : ℤ) * (X^4 * F) + X^5 * F := by
    simp only [map_ofNat]
    ring
  have top : (4 : PowerSeries ℤ) * X^3 * (7+2*X) =
      C (28 : ℤ) * X^3 + C (8 : ℤ) * X^4 := by
    simp only [map_ofNat]
    ring
  change F * _ = _
  rw [expand, top]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, F, coeff_mk]
  by_cases hn : 5 ≤ n
  · specialize h n hn
    grind
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4]

/- 取每第三项的 Fibonacci 子列满足二阶递推。 -/
private def fibPart (k : ℕ) : ℤ := Nat.fib (3 * (k+1) + 2)

private theorem fib_step (k : ℕ) : fibPart (k+2) = 4 * fibPart (k+1) + fibPart k := by
  have stride (m : ℕ) :
      (Nat.fib (m+6) : ℤ) = 4 * (Nat.fib (m+3) : ℤ) + Nat.fib m := by
    have step (j : ℕ) : (Nat.fib (j+2) : ℤ) = Nat.fib j + (Nat.fib (j+1) : ℤ) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    linear_combination
      step (m+4) + step (m+3) + 2 * step (m+2) - step (m+1) + step m
  unfold fibPart
  rw [show 3*(k+2+1)+2 = 3*(k+1)+2+6 by omega, show 3*(k+1+1)+2 = 3*(k+1)+2+3 by omega]
  exact stride _

private theorem partial_sum (n : ℕ) : 2 * A099919 n = (Nat.fib (3*n+2) : ℤ) - 1 := by
  induction n with
  | zero => simp [A099919]
  | succ n ih =>
    unfold A099919 at *
    rw [Finset.sum_range_succ]
    have h := @Nat.fib_add_two (3*(n+1))
    have g := @Nat.fib_add_two (3*n+2)
    rw [show 3*n+2+2 = 3*(n+1)+1 by omega, show 3*n+2+1 = 3*(n+1) by omega] at g
    omega

private def predicted (k : ℕ) : ℤ := 2 * A057080 k - fibPart k + 3

private theorem predicted_step (k : ℕ) :
    predicted (k+5) = 13 * predicted (k+4) - 44 * predicted (k+3) +
      28 * predicted (k+2) + 5 * predicted (k+1) - predicted k := by
  have t (j : ℕ) : A057080 (j+2) = 8 * A057080 (j+1) - A057080 j := by
    rw [A057080]
  unfold predicted
  linear_combination
    2 * (t (k+3) - 5 * t (k+2) + 3 * t (k+1) + t k) -
    (fib_step (k+3) - 9 * fib_step (k+2) + 9 * fib_step (k+1) - fib_step k)

private theorem doubled (k : ℕ) : 2 * a (k+1) = predicted k := by
  obtain ⟨_,h1,h2,h3,h4,h5⟩ := initial
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => rw [h1]; decide +kernel
    | 1 => rw [h2]; decide +kernel
    | 2 => rw [h3]; decide +kernel
    | 3 => rw [h4]; decide +kernel
    | 4 => rw [h5]; decide +kernel
    | k+5 =>
      rw [predicted_step, ← ih (k+4) (by omega), ← ih (k+3) (by omega),
        ← ih (k+2) (by omega), ← ih (k+1) (by omega), ← ih k (by omega)]
      linear_combination 2 * recurrence (k+1)

theorem formulas (n : ℕ) (hn : 1 ≤ n) :
    2 * a n = 2 * A057080 (n-1) - ((Nat.fib (3*n+2) : ℤ) - 3) ∧
    a n = A057080 (n-1) - A099919 n + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have h := doubled k
  unfold predicted fibPart at h
  have hs := partial_sum (k+1)
  rw [Nat.add_sub_cancel]
  constructor <;> omega

end OMA.SpectreTotal

open OMA.SpectreTotal in
theorem OMA.solution : type_of% @OMA.S_oeis_a400812_c2.main := by
  obtain ⟨h0,h1,h2,h3,h4,_⟩ := initial
  exact ⟨at_index, generating _ h0 h1 h2 h3 h4 at_index, formulas⟩
