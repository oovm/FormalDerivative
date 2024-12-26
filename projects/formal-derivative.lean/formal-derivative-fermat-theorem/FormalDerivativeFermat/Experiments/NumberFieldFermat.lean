import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Tactic

/-!
# 数域上的费马反例与 `n = 3` 的曲线判据机制

本文件把三条款式反例的代数核心，以及 `n = 3` 情形与椭圆曲线
`E : v^2 = u^3 - 432` 的双向对应，做成可验收的定理。

## 1. `Q(√-7)` 的四次方反例

在 `Q(√-7)` 的整数环 `Z[(1+√-7)/2]` 中取 `a = (1+√-7)/2`、`b = (1-√-7)/2`。
`a + b = 1`、`ab = 2`（两者范数都是 `2`，故都不是单位），于是

`a^4 + b^4 = (a^2 + b^2)^2 - 2 (ab)^2 = 9 - 8 = 1`。

本文件证明一般交换环中的恒等式 `a + b = 1 → ab = 2 → a^4 + b^4 = 1`，
以及 `a`、`b` 都是 `X^2 - X + 2`（判别式 `-7`）的根。对照：`Q(√2)`
对每个 `n ≥ 4` 都没有非平凡解（Kraus, J. Number Theory 2004），
两者整数环都唯一分解、单位根都只有 `±1`。

## 2. `Q(√5)` 的三次反例

`(9+√5)^3 + (9-√5)^3 = 12^3`，在 `Z[√5]` 中成立；两个实嵌入下
`9 ± √5` 都为正，故这是全正代数整数解。

## 3. `Q(√-3)` 的单位根族

`ζ^2 - ζ + 1 = 0` 时 `ζ^6 = 1` 且 `ζ (1 - ζ) = 1`（`1 - ζ = ζ⁻¹`），于是对
每个 `p ≡ ±1 (mod 6)`，`ζ^p + (1-ζ)^p = 1`。每个素数 `p ≥ 5` 都满足
`p ≡ ±1 (mod 6)`，所以固定域 `Q(√-3)` 对所有素指数都有（坐标不依赖 `p` 的）
解。

## 4. `n = 3` 的曲线机制

`X^3 + Y^3 = Z^3`、`X + Y ≠ 0` 时，`u = 12 Z/(X+Y)`、`v = 36 (X-Y)/(X+Y)`
满足 `v^2 = u^3 - 432`；反过来 `v^2 = u^3 - 432` 给出
`(36+v)^3 + (36-v)^3 = (6u)^3`。平凡解 `(0,1,1)`、`(1,0,1)` 对应
`(12,-36)`、`(12,36)`，第三个平凡点 `(1,-1,0)` 对应无穷远点。
因此"`K` 上有非平凡立方解"等价于 `E(K)` 除这三个平凡点外还有点，
即 `rank E(K) > 0` 或 `#E(K)_tors > 3`。秩与挠点的计算不在本文件范围。
-/

namespace FormalDerivative

/-! ## 1. `Q(√-7)` 的四次方反例 -/

section FourthPower

variable {R : Type*} [CommRing R]

/-- **四次方反例的核心恒等式**：`a + b = 1`、`a b = 2` 时 `a^4 + b^4 = 1`。 -/
theorem fourth_power_of_sum_one_mul_two {a b : R} (hsum : a + b = 1) (hmul : a * b = 2) :
    a ^ 4 + b ^ 4 = 1 := by
  have hsum2 : (a + b) ^ 2 = 1 := by rw [hsum]; norm_num
  have hm2 : 2 * (a * b) = 4 := by rw [hmul]; norm_num
  have hsq : a ^ 2 + b ^ 2 = -3 := by
    calc a ^ 2 + b ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 - 2 * (a * b) := by ring
      _ = (a + b) ^ 2 - 2 * (a * b) := by ring
      _ = 1 - 4 := by rw [hsum2, hm2]
      _ = -3 := by norm_num
  have h4 : a ^ 4 + b ^ 4 = (a ^ 2 + b ^ 2) ^ 2 - 2 * (a * b) ^ 2 := by ring
  rw [h4, hsq, hmul]
  norm_num

/-- `2 ≠ 0` 时反例非平凡：`a ≠ 0`、`b ≠ 0`。 -/
theorem fourth_power_counterexample_nonzero {a b : R} (h2 : (2 : R) ≠ 0) (hmul : a * b = 2) :
    a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · rintro rfl
    rw [zero_mul] at hmul
    exact h2 hmul.symm
  · rintro rfl
    rw [mul_zero] at hmul
    exact h2 hmul.symm

/-- `a`、`b` 都是 `X^2 - X + 2` 的根：判别式 `1 - 8 = -7`，即 `Q(√-7)` 的
整数环中的代数整数，且 `ab = 2` 说明范数为 `2`（非单位）。 -/
theorem fourth_power_quadratic {a b : R} (hsum : a + b = 1) (hmul : a * b = 2) :
    a ^ 2 - a + 2 = 0 ∧ b ^ 2 - b + 2 = 0 := by
  have hb : b = 1 - a := by linear_combination hsum
  have ha : a = 1 - b := by linear_combination hsum
  have hm1 : a * (1 - a) = 2 := by rw [← hb]; exact hmul
  have hm2 : (1 - b) * b = 2 := by rw [← ha]; exact hmul
  constructor
  · have : a ^ 2 - a + 2 = -(a * (1 - a) - 2) := by ring
    rw [this, hm1]
    norm_num
  · have : b ^ 2 - b + 2 = -((1 - b) * b - 2) := by ring
    rw [this, hm2]
    norm_num

end FourthPower

/-! ## 2. `Q(√5)` 的三次反例 -/

section CubicSqrtFive

/-- `Z[√5]` 中的三次反例：`(9+√5)^3 + (9-√5)^3 = 12^3`。 -/
theorem cubic_sqrt_five :
    ((9 : Zsqrtd 5) + Zsqrtd.sqrtd) ^ 3 + ((9 : Zsqrtd 5) - Zsqrtd.sqrtd) ^ 3 =
      (12 : Zsqrtd 5) ^ 3 := by
  decide

/-- 两个实嵌入下 `9 ± √5` 都为正：解是全正代数整数。 -/
theorem cubic_sqrt_five_positive :
    (0 : ℝ) < 9 + Real.sqrt 5 ∧ (0 : ℝ) < 9 - Real.sqrt 5 := by
  have h5 : Real.sqrt 5 < 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  constructor <;> nlinarith [Real.sqrt_nonneg 5]

end CubicSqrtFive

/-! ## 3. `Q(√-3)` 的单位根族 -/

section SixthRootOfUnity

variable {R : Type*} [CommRing R]

/-- `ζ^2 - ζ + 1 = 0` 给出 `ζ^6 = 1` 与 `ζ (1 - ζ) = 1`（`1 - ζ = ζ⁻¹`）。 -/
theorem sixth_root_basic {ζ : R} (h : ζ ^ 2 - ζ + 1 = 0) :
    ζ ^ 6 = 1 ∧ ζ * (1 - ζ) = 1 := by
  have h3 : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * h
  constructor
  · rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, h3]
    norm_num
  · linear_combination -h

/-- `ζ^6 = 1` 时指数可按模 `6` 约化：`ζ^p = ζ^(p % 6)`。 -/
theorem pow_mod_six {ζ : R} (h6 : ζ ^ 6 = 1) (p : ℕ) : ζ ^ p = ζ ^ (p % 6) := by
  conv_lhs => rw [← Nat.mod_add_div p 6]
  rw [pow_add, pow_mul, h6, one_pow, mul_one]

/-- 单位根族：`p ≡ ±1 (mod 6)` 时 `ζ^p + (1-ζ)^p = 1`。 -/
theorem sixth_root_pow_add {ζ : R} (h : ζ ^ 2 - ζ + 1 = 0) {p : ℕ}
    (hp : p % 6 = 1 ∨ p % 6 = 5) : ζ ^ p + (1 - ζ) ^ p = 1 := by
  obtain ⟨h6, hζc⟩ := sixth_root_basic h
  have hc6 : (1 - ζ) ^ 6 = 1 := by
    have h1 : (ζ * (1 - ζ)) ^ 6 = 1 := by rw [hζc]; norm_num
    rw [mul_pow, h6, one_mul] at h1
    exact h1
  rw [pow_mod_six h6 p, pow_mod_six hc6 p]
  rcases hp with hp | hp
  · rw [hp]
    ring
  · rw [hp]
    linear_combination (5 * ζ ^ 2 - 5 * ζ) * h

/-- 素数 `p ≥ 5` 满足 `p % 6 = 1` 或 `p % 6 = 5`。 -/
theorem prime_mod_six_eq_one_or_five {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have hpk : p = 6 * (p / 6) + p % 6 := (Nat.div_add_mod p 6).symm
  have hlt : p % 6 < 6 := Nat.mod_lt p (by norm_num)
  interval_cases h : p % 6
  · have hdvd : (2 : ℕ) ∣ p := ⟨3 * (p / 6), by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  · exact Or.inl rfl
  · have hdvd : (2 : ℕ) ∣ p := ⟨3 * (p / 6) + 1, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  · have hdvd : (3 : ℕ) ∣ p := ⟨2 * (p / 6) + 1, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
    omega
  · have hdvd : (2 : ℕ) ∣ p := ⟨3 * (p / 6) + 2, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd
    omega
  · exact Or.inr rfl

end SixthRootOfUnity

/-! ## 4. `n = 3` 与椭圆曲线 `v^2 = u^3 - 432`

`X^3 + Y^3 = Z^3` 在取定平凡点 `(1,-1,0)` 后同构于 `E : v^2 = u^3 - 432`；
原曲线上恰有三个平凡点，对应 `E` 的无穷远点与 `(12, ±36)`。

只做双向代数对应；`E(K)` 的秩与挠点（判据的算术一侧）不在本文件范围。
-/

section CubicCurve

/-- **正向**：三次费马解经 `u = 12Z/(X+Y)`、`v = 36(X-Y)/(X+Y)` 落在
`v^2 = u^3 - 432` 上。 -/
theorem fermat_three_to_mordell {X Y Z u v : ℚ} (h : X ^ 3 + Y ^ 3 = Z ^ 3)
    (hXY : X + Y ≠ 0) (hu : u = 12 * Z / (X + Y)) (hv : v = 36 * (X - Y) / (X + Y)) :
    v ^ 2 = u ^ 3 - 432 := by
  rw [hu, hv]
  field_simp
  nlinarith [h]

/-- **反向**：`E` 上的点 `(u, v)` 给出三次费马解 `(36+v, 36-v, 6u)`。 -/
theorem mordell_to_fermat_three {u v : ℚ} (h : v ^ 2 = u ^ 3 - 432) :
    (36 + v) ^ 3 + (36 - v) ^ 3 = (6 * u) ^ 3 := by
  nlinarith [h]

/-- 反向上，`u ≠ 0` 且 `v ≠ ±36` 时解非平凡（三坐标都非零）。 -/
theorem mordell_to_fermat_three_nontrivial {u v : ℚ} (hu : u ≠ 0) (hv₁ : v ≠ 36)
    (hv₂ : v ≠ -36) : 36 + v ≠ 0 ∧ 36 - v ≠ 0 ∧ 6 * u ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hv₂ (by linarith)
  · intro h
    exact hv₁ (by linarith)
  · intro h
    exact hu (by linarith)

/-- `(12, ±36)` 是 `E` 上的有理解。 -/
theorem mordell_trivial_points :
    (36 : ℚ) ^ 2 = 12 ^ 3 - 432 ∧ (-36 : ℚ) ^ 2 = 12 ^ 3 - 432 := by
  norm_num

/-- 平凡解 `(0,1,1)`、`(1,0,1)` 的像分别为 `(12,-36)`、`(12,36)`。 -/
theorem trivial_triples_map :
    (12 * (1 : ℚ) / (0 + 1) = 12 ∧ 36 * ((0 : ℚ) - 1) / (0 + 1) = -36) ∧
      (12 * (1 : ℚ) / (1 + 0) = 12 ∧ 36 * ((1 : ℚ) - 0) / (1 + 0) = 36) := by
  norm_num

end CubicCurve

/-! ## 5. 对数权重的配平：四次方反例的两条检验

取乘法群到加法群的形式权重 `ℓ`，令 `D(t) = t · ℓ(t)`（只要求乘积法则）。
对非零解 `x^n + y^n = 1`，"配平"指 `D(x^n) + D(y^n) = D(1)`。

* 若 `ℓ` 取值在 `ℚ`，而 `x^n ∉ ℚ`，配平迫使 `ℓ(x) = ℓ(y) = 0`：
  找不到非退化配平权重只说明权重范围太窄，不能据此判无解。
* 若把权重放宽到 `K`，四次方反例上存在配平权重：
  `ℓ(a) = b^4`、`ℓ(b) = -a^4` 时两项配平，且区分两项的 Wronskian 为 `-64`。
  存在非退化配平权重也完全可以与费马解共存。

这两条都是代数推论；具体权重由素理想赋值给出（`(a)`、`(b)` 是范数 `2` 的
不同素理想），赋值的存在性本文件未形式化。
-/

section LogWeight

variable {K : Type*} [Field K]

/-- 对数权重的定义：在非零元的乘法上是加性的，且 `ℓ 1 = 0`。 -/
def IsLogWeight (l : K → K) : Prop :=
  (∀ x y : K, x ≠ 0 → y ≠ 0 → l (x * y) = l x + l y) ∧ l 1 = 0

/-- `ℓ(x^n) = n · ℓ(x)`。 -/
theorem IsLogWeight.pow {l : K → K} (hl : IsLogWeight l) {x : K} (hx : x ≠ 0) (n : ℕ) :
    l (x ^ n) = (n : K) * l x := by
  induction n with
  | zero => simpa using hl.2
  | succ k ih =>
    rw [pow_succ]
    have hxk : x ^ k ≠ 0 := pow_ne_zero k hx
    rw [hl.1 _ _ hxk hx, ih]
    push_cast
    ring

/-- **配平方程**：`x^n + y^n = 1` 且配平时，`A (ℓ x - ℓ y) = -ℓ y`，`A = x^n`。 -/
theorem log_weight_balance [CharZero K] {l : K → K} (hl : IsLogWeight l)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (hxy : x ^ n + y ^ n = 1)
    (hbal : x ^ n * l (x ^ n) + y ^ n * l (y ^ n) = 0) :
    x ^ n * (l x - l y) = -(l y) := by
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hB : y ^ n = 1 - x ^ n := by linear_combination hxy
  rw [hl.pow hx n, hl.pow hy n] at hbal
  rw [hB] at hbal
  have hfac : (n : K) * (x ^ n * l x + (1 - x ^ n) * l y) = 0 := by
    rw [← hbal]
    ring
  have hzero : x ^ n * l x + (1 - x ^ n) * l y = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hnK
  linear_combination hzero

/-- **有理值权重必然零化**：`A ∉ ℚ` 时，配平 `A (s - t) = -t` 迫使 `s = t = 0`。 -/
theorem rational_log_weight_vanishes [CharZero K] {A : K}
    (hA : A ∉ Set.range ((↑) : ℚ → K)) {s t : ℚ}
    (h : A * ((s : K) - (t : K)) = -(t : K)) : s = 0 ∧ t = 0 := by
  by_cases hst : s = t
  · have ht : t = 0 := by
      have h0 : (t : K) = ((0 : ℚ) : K) := by
        have h' := h
        rw [hst, sub_self, mul_zero] at h'
        linear_combination h'
      exact Rat.cast_injective h0
    exact ⟨hst.trans ht, ht⟩
  · exfalso
    have hne : ((s : K) - (t : K)) ≠ 0 := by
      intro h0
      exact hst (Rat.cast_injective (sub_eq_zero.mp h0))
    have hq : A = ((-(t) / (s - t) : ℚ) : K) := by
      push_cast
      field_simp
      linear_combination h
    exact hA ⟨-(t) / (s - t), hq.symm⟩

/-- `X^2 - X + 2 = 0` 的解满足 `a^4 = 2 - 3a`。 -/
theorem fourth_power_eq_two_sub_three {a : K} (h : a ^ 2 - a + 2 = 0) :
    a ^ 4 = 2 - 3 * a := by
  linear_combination (a ^ 2 + a - 1) * h

/-- `X^2 - X + 2 = 0` 的解满足 `a^4 ∉ ℚ`（判别式 `-7` 不是有理平方）。 -/
theorem fourth_power_not_rational [CharZero K] {a : K} (h : a ^ 2 - a + 2 = 0) :
    a ^ 4 ∉ Set.range ((↑) : ℚ → K) := by
  rintro ⟨q, hq⟩
  rw [fourth_power_eq_two_sub_three h] at hq
  have haQ : ∃ r : ℚ, (r : K) = a := by
    refine ⟨(2 - q) / 3, ?_⟩
    push_cast
    linear_combination (-1 / 3) * hq
  obtain ⟨r, hr⟩ := haQ
  have hr2 : r ^ 2 - r + 2 = 0 := by
    have h' : ((r ^ 2 - r + 2 : ℚ) : K) = ((0 : ℚ) : K) := by
      push_cast
      rw [hr]
      exact h
    exact Rat.cast_injective h'
  nlinarith [sq_nonneg (r - 1 / 2)]

/-- **反例检验**：`a^2 - a + 2 = 0`（故 `a^4 ∉ ℚ`）时，任何能配平 `a^4 + b^4 = 1`
的有理值权重都零化两项。 -/
theorem rational_weight_blind_on_counterexample [CharZero K] {a : K}
    (h : a ^ 2 - a + 2 = 0) {s t : ℚ}
    (hbal : a ^ 4 * ((s : K) - (t : K)) = -(t : K)) : s = 0 ∧ t = 0 :=
  rational_log_weight_vanishes (fourth_power_not_rational h) hbal

/-- **放宽到 `K` 值权重**：若 `ℓ(a) = b^4`、`ℓ(b) = -a^4`、`ab = 2`、`a^4 + b^4 = 1`，
则 `D(t) = t ℓ(t)` 在 `a^4 + b^4 = 1` 上配平，且区分两项的 Wronskian 为 `-64`。 -/
theorem log_weight_balance_and_wronskian {l : K → K} (hl : IsLogWeight l)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hla : l a = b ^ 4) (hlb : l b = -a ^ 4) (hab : a * b = 2)
    (h4 : a ^ 4 + b ^ 4 = 1) :
    a ^ 4 * l (a ^ 4) + b ^ 4 * l (b ^ 4) = 0 ∧
      a ^ 4 * (b ^ 4 * l (b ^ 4)) - b ^ 4 * (a ^ 4 * l (a ^ 4)) = -64 := by
  have hla4 : l (a ^ 4) = 4 * b ^ 4 := by
    rw [hl.pow ha 4, hla]
    push_cast
    ring
  have hlb4 : l (b ^ 4) = -4 * a ^ 4 := by
    rw [hl.pow hb 4, hlb]
    push_cast
    ring
  have h2 : a ^ 4 * b ^ 4 = 16 := by
    rw [← mul_pow, hab]
    norm_num
  constructor
  · rw [hla4, hlb4]
    ring
  · rw [hla4, hlb4]
    have hEq : a ^ 4 * (b ^ 4 * (-4 * a ^ 4)) - b ^ 4 * (a ^ 4 * (4 * b ^ 4)) =
        -(4 * (a ^ 4 * b ^ 4)) * (a ^ 4 + b ^ 4) := by ring
    rw [hEq, h2, h4]
    norm_num

end LogWeight

end FormalDerivative
