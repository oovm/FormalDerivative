import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 哥德巴赫门槛的数值层证书

18 号蓝图 §14/§15 审计数值的机器核验（第三轮自复核的第四轮——数值层零人工）：

* `omega_quadratic`：精确平衡点 $\omega=(103-\sqrt{30803/3})/64$ 满足
  $96\omega^2-309\omega+8=0$（§14.1 重推的二次方程）；
* `omega_lt_inv32`、`balance_eq`：$\omega<1/32$ 与平衡式
  $2(4/\omega-1)=1+50/(1-32\omega)$（SS (6.26)）；
* `six28`：$(2e(4/\omega-1))^2<685090$（SS (6.28)，余量 $0.78$ 的机器确认——
  经 $101.32949553<\sqrt{30803/3}<101.32949555$ 与 `Real.exp_one_lt_d9` 的有理夹逼）；
* `station_*` / `not_station_*`：窗口绑定门槛 $985400p^2$ 的首站表
  （$3^{15},5^{11},7^{10},11^8$ 过；$3^{14},7^9$ 不过，§12.1/§14.1）；
* `band_ratios_tau6` / `tau6_constants` / `station_7_9_tau6`：§16.5 网格优化
  $\tau=.006$（带 II′ 吸收约束 $\tau<.0066$ 内的最大三位小数格点）——比率 $\varepsilon_0\ge.0125$、
  $\delta_0\ge.0123$，$C\le161.31$，平方门槛 $(2eC)^2<770000$，窗口门槛降至 $770000p^2$，
  $7^9$ 恢复通过，首站表回到 SS (1.6) 的 $\mathbb F_{3^{15}},\mathbb F_{5^{11}},\mathbb F_{7^9},\mathbb F_{11^8}$。
-/

namespace FormalDerivativeParity

noncomputable section

open scoped Classical

/-- 精确平衡点 $\omega=(103-\sqrt{30803/3})/64$（SS (6.27)）。 -/
def omegaBal : ℝ := (103 - Real.sqrt (30803 / 3)) / 64

/-- $\sqrt{30803/3}$ 的两侧有理夹逼（8 位小数）。 -/
theorem sqrt30803_bounds :
    (101.32949553 : ℝ) < Real.sqrt (30803 / 3) ∧
      Real.sqrt (30803 / 3) < 101.32949555 := by
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by positivity)]
    norm_num
  · rw [Real.sqrt_lt' (by positivity)]
    norm_num

/-- $\omega>0$。 -/
theorem omega_pos : 0 < omegaBal := by
  obtain ⟨h1, h2⟩ := sqrt30803_bounds
  unfold omegaBal
  linarith

/-- $\omega<1/32$（SS $\omega<1/32$ 前提）。 -/
theorem omega_lt_inv32 : omegaBal < 1 / 32 := by
  obtain ⟨h1, _⟩ := sqrt30803_bounds
  unfold omegaBal
  linarith

/-- 区间夹逼：$0.02610163203125<\omega<0.02610163234375$。 -/
theorem omega_interval :
    (0.02610163203125 : ℝ) < omegaBal ∧ omegaBal < 0.02610163234375 := by
  obtain ⟨h1, h2⟩ := sqrt30803_bounds
  refine ⟨?_, ?_⟩
  · unfold omegaBal
    linarith
  · unfold omegaBal
    linarith

/-- 平衡二次方程：$96\omega^2-309\omega+8=0$（§14.1）。 -/
theorem omega_quadratic : 96 * omegaBal ^ 2 - 309 * omegaBal + 8 = 0 := by
  set s : ℝ := Real.sqrt (30803 / 3) with hsd
  have hs2 : s ^ 2 = 30803 / 3 := by rw [hsd]; exact Real.sq_sqrt (by positivity)
  have key : 96 * (103 - s) ^ 2 - 309 * 64 * (103 - s) + 8 * 4096
      = 96 * (s ^ 2 - 30803 / 3) := by ring
  have hnum : 96 * (103 - s) ^ 2 - 309 * 64 * (103 - s) + 8 * 4096 = 0 := by
    rw [key, hs2, sub_self, mul_zero]
  have hcalc : 96 * ((103 - s) / 64) ^ 2 - 309 * ((103 - s) / 64) + 8
      = (96 * (103 - s) ^ 2 - 309 * 64 * (103 - s) + 8 * 4096) / 4096 := by
    field_simp
    ring
  rw [show omegaBal = (103 - s) / 64 from by rw [hsd]; rfl]
  rw [hcalc, hnum, zero_div]

/-- 平衡式 SS (6.26)：$2(4/\omega-1)=1+50/(1-32\omega)$。 -/
theorem balance_eq : 2 * (4 / omegaBal - 1) = 1 + 50 / (1 - 32 * omegaBal) := by
  have hq := omega_quadratic
  have hp : 0 < omegaBal := omega_pos
  have hd : (1 : ℝ) - 32 * omegaBal ≠ 0 := by linarith [omega_lt_inv32]
  have h2 : 2 * (4 / omegaBal - 1) = (8 - 2 * omegaBal) / omegaBal := by
    field_simp [hp.ne']
    ring
  have h3 : 1 + 50 / (1 - 32 * omegaBal) = (51 - 32 * omegaBal) / (1 - 32 * omegaBal) := by
    field_simp [hd]
    ring
  rw [h2, h3, div_eq_div_iff hp.ne' hd]
  nlinarith

/-- SS (6.28) 机器确认：$(2e(4/\omega-1))^2<685090$（余量 $0.78$）。 -/
theorem six28 : (2 * Real.exp 1 * (4 / omegaBal - 1)) ^ 2 < 685090 := by
  obtain ⟨hwlo, hwhi⟩ := omega_interval
  have hp : 0 < omegaBal := omega_pos
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hdiv : 4 / omegaBal < 4 / (0.02610163203125 : ℝ) :=
    (div_lt_div_iff₀ hp (by norm_num : (0 : ℝ) < (0.02610163203125 : ℝ))).mpr
      (by nlinarith)
  have hX : 2 * Real.exp 1 * (4 / omegaBal - 1) <
      2 * (2.7182818286 : ℝ) * (4 / (0.02610163203125 : ℝ) - 1) := by
    have h₁ : 2 * Real.exp 1 * (4 / omegaBal - 1) <
        2 * Real.exp 1 * (4 / (0.02610163203125 : ℝ) - 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    have h₂ : 2 * Real.exp 1 * (4 / (0.02610163203125 : ℝ) - 1) <
        2 * (2.7182818286 : ℝ) * (4 / (0.02610163203125 : ℝ) - 1) :=
      mul_lt_mul_of_pos_right (by nlinarith) (by norm_num)
    linarith
  have hnonneg : 0 ≤ 2 * Real.exp 1 * (4 / omegaBal - 1) := by
    refine mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.exp_pos 1))) ?_
    have h1 : (1 : ℝ) < 4 / omegaBal :=
      (lt_div_iff₀ hp).mpr (by nlinarith [hwhi])
    linarith
  have hfinal : (2 * (2.7182818286 : ℝ) * (4 / (0.02610163203125 : ℝ) - 1)) ^ 2
      < 685090 := by norm_num
  have hY : 0 ≤ 2 * (2.7182818286 : ℝ) * (4 / (0.02610163203125 : ℝ) - 1) := by
    linarith [hX, hnonneg]
  calc (2 * Real.exp 1 * (4 / omegaBal - 1)) ^ 2
      < (2 * (2.7182818286 : ℝ) * (4 / (0.02610163203125 : ℝ) - 1)) ^ 2 := by
        nlinarith [hX, hnonneg, hY]
    _ < 685090 := hfinal

/-- 首站表（窗口绑定门槛 $985400p^2$，§12.1/§14.1）：全部通过。 -/
theorem station_3 : (985400 * 9 : ℕ) < 3 ^ 15 := by norm_num
theorem station_5 : (985400 * 25 : ℕ) < 5 ^ 11 := by norm_num
theorem station_7 : (985400 * 49 : ℕ) < 7 ^ 10 := by norm_num
theorem station_11 : (985400 * 121 : ℕ) < 11 ^ 8 := by norm_num

/-- 落选站：$3^{14}$、$7^9$ 不过窗口门槛（§14.4/§15.3）。 -/
theorem not_station_3_14 : (3 ^ 14 : ℕ) < 985400 * 9 := by norm_num
theorem not_station_7_9 : (7 ^ 9 : ℕ) < 985400 * 49 := by norm_num

/-- 五带平凡界指数均 $<1$（命题 13.4 最终版，§15.2）。 -/
theorem band_exponents_lt_one :
    (9919 : ℝ) / 10000 < 1 ∧ (9939 : ℝ) / 10000 < 1 ∧ (9989 : ℝ) / 10000 < 1 := by
  norm_num

/-- 带 III 比率下界（引理 16.1 的数值核心，机器验证）：带约束
$d\ge\frac{n-1}{2}+\tau n$、$k\ge k_0=\frac{n-1}{2-\omega}$、$d\le k-2$、
$m=n-k$、$z=\frac{d+m}{2}$ 之下 $\frac{d-z}{z}\ge.0110$、$\frac{d-z}{k}\ge.0108$。
（$\delta$ 单调性关键点：$\frac{d-z}{k}=\frac12+\frac{d-n}{2k}$ 随 $k$ 增，最坏在
$k=k_0$——§16 展开中的"虚惊"即误在此处除以 $n$。） -/
theorem band_ratios {n d k m z : ℝ} (hn : (1000000 : ℝ) ≤ n)
    (hd : (n - 1) / 2 + (0.005 : ℝ) * n ≤ d) (hd2 : d ≤ k - 2)
    (hk0 : (n - 1) / (2 - omegaBal) ≤ k) (hk2 : k ≤ n - 2)
    (hm : m = n - k) (hz : z = (d + m) / 2) :
    (0.0110 : ℝ) ≤ (d - z) / z ∧ (0.0108 : ℝ) ≤ (d - z) / k := by
  obtain ⟨hωlo, hωhi⟩ := omega_interval
  have h2b : 2 - omegaBal ≤ (1.973898368 : ℝ) := by linarith
  have h2pos : (0 : ℝ) < 2 - omegaBal := by linarith [hωhi]
  have hinv : (1 : ℝ) / (2 - omegaBal) ≥ 0.5066115 := by
    refine (le_div_iff₀ (by linarith)).mpr ?_
    nlinarith [h2b]
  have hkk : k ≥ 0.5066115 * (n - 1) := by
    calc k ≥ (n - 1) / (2 - omegaBal) := hk0
      _ = (n - 1) * (1 / (2 - omegaBal)) := by field_simp
      _ ≥ (n - 1) * 0.5066115 := by gcongr; linarith
      _ = 0.5066115 * (n - 1) := by ring
  have hdw : d ≥ 0.505 * n - 0.5 := by linarith
  have hmup : m ≤ 0.4934 * n + 1 := by
    rw [hm]
    nlinarith [hkk]
  have hdm : 0 < d - m := by nlinarith
  have hzpos : 0 < z := by nlinarith [hz, hm, hk2]
  have hkpos : (0 : ℝ) < k := by nlinarith [hkk, hn]
  refine ⟨?_, ?_⟩
  · have h1 : (d - z) / z = (d - m) / (d + m) := by
      rw [hz]
      field_simp
      ring
    rw [h1]
    refine (le_div_iff₀ (by nlinarith)).mpr ?_
    nlinarith [hdw, hmup]
  · have h1 : (d - z) / k = (d - m) / (2 * k) := by
      rw [hz]
      ring
    rw [h1]
    refine (le_div_iff₀ (by nlinarith)).mpr ?_
    nlinarith [hdw, hkk, hm]

/-- 带 III 比率下界，$\tau=.006$ 网格点（§16.5 优化）：目标 $.0125/.0123$，
带 II′ 吸收指数 $.506+.4934=.9994<1$（$\lambda_2\ge.0006$）。 -/
theorem band_ratios_tau6 {n d k m z : ℝ} (hn : (1000000 : ℝ) ≤ n)
    (hd : (n - 1) / 2 + (0.006 : ℝ) * n ≤ d) (hd2 : d ≤ k - 2)
    (hk0 : (n - 1) / (2 - omegaBal) ≤ k) (hk2 : k ≤ n - 2)
    (hm : m = n - k) (hz : z = (d + m) / 2) :
    (0.0125 : ℝ) ≤ (d - z) / z ∧ (0.0123 : ℝ) ≤ (d - z) / k := by
  obtain ⟨hωlo, hωhi⟩ := omega_interval
  have h2b : 2 - omegaBal ≤ (1.973898368 : ℝ) := by linarith
  have h2pos : (0 : ℝ) < 2 - omegaBal := by linarith [hωhi]
  have hinv : (1 : ℝ) / (2 - omegaBal) ≥ 0.5066115 := by
    refine (le_div_iff₀ (by linarith)).mpr ?_
    nlinarith [h2b]
  have hkk : k ≥ 0.5066115 * (n - 1) := by
    calc k ≥ (n - 1) / (2 - omegaBal) := hk0
      _ = (n - 1) * (1 / (2 - omegaBal)) := by field_simp
      _ ≥ (n - 1) * 0.5066115 := by gcongr; linarith
      _ = 0.5066115 * (n - 1) := by ring
  have hdw : d ≥ 0.506 * n - 0.5 := by linarith
  have hmup : m ≤ 0.4934 * n + 1 := by
    rw [hm]
    nlinarith [hkk]
  have hzpos : 0 < z := by nlinarith [hz, hm, hk2]
  refine ⟨?_, ?_⟩
  · have h1 : (d - z) / z = (d - m) / (d + m) := by
      rw [hz]
      field_simp
      ring
    rw [h1]
    refine (le_div_iff₀ (by nlinarith)).mpr ?_
    nlinarith [hdw, hmup]
  · have h1 : (d - z) / k = (d - m) / (2 * k) := by
      rw [hz]
      ring
    rw [h1]
    refine (le_div_iff₀ (by nlinarith)).mpr ?_
    nlinarith [hdw, hkk, hm]

/-- $\tau=.006$ 网格的门槛常数链（§16.5）：$C=\max\{1+2/.0125,\,1/.0125+1/.0123\}\le161.3$、
$(2e\cdot161.3)^2<770000$、带 II′ 指数 $.9994<1$、$770000\cdot9<3^{15}$。 -/
theorem tau6_constants :
    (max (1 + 2 / (0.0125 : ℝ)) (1 / 0.0125 + 1 / 0.0123) : ℝ) ≤ 161.31 ∧
      (2 * Real.exp 1 * 161.31) ^ 2 < 770000 ∧
      ((0.506 : ℝ) + 0.4934 < 1) ∧ ((770000 * 9 : ℕ) < 3 ^ 15) := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · refine max_le ?_ ?_
    · norm_num
    · norm_num
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : 2 * Real.exp 1 < 2 * (2.7182818286 : ℝ) :=
      mul_lt_mul_of_pos_left he (by norm_num)
    have hX : 2 * Real.exp 1 * 161.31 < 2 * (2.7182818286 : ℝ) * 161.31 :=
      mul_lt_mul_of_pos_right h2 (by norm_num)
    have hnonneg : 0 ≤ 2 * Real.exp 1 * 161.31 := by positivity
    have hY : 0 ≤ 2 * (2.7182818286 : ℝ) * 161.31 := by positivity
    have hb : (2 * (2.7182818286 : ℝ) * 161.31) ^ 2 < 770000 := by norm_num
    nlinarith [hX, hnonneg, hY]

/-- $\tau=.006$ 下 $7^9$ 恢复通过（$770000\cdot49<7^9$，§16.5 首站表回到 SS (1.6)）。 -/
theorem station_7_9_tau6 : (770000 * 49 : ℕ) < 7 ^ 9 := by norm_num

/-- $\tau=.006$ 门槛 $770000p^2$ 的首站表其余站点（§16.5）。 -/
theorem station_3_tau6 : (770000 * 9 : ℕ) < 3 ^ 15 := by norm_num
theorem station_5_tau6 : (770000 * 25 : ℕ) < 5 ^ 11 := by norm_num
theorem station_11_tau6 : (770000 * 121 : ℕ) < 11 ^ 8 := by norm_num

end

end FormalDerivativeParity
