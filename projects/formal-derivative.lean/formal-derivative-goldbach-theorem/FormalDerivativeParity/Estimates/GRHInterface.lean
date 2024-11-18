import FormalDerivativeParity.Estimates.CRTDecomposition
import FormalDerivativeParity.Estimates.SquarefreeRootClasses
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-!
# 解析输入的显式接口：Dirichlet GRH 与等差数列素数计数误差

本模块只搭一条**条件性对照实验**的接口，不改变任何无条件结果：

* 固定和双射、固定模数 `3·5·7` 上界、平方自由模数的根类计数都保持无条件；
* 真正需要素数分布的地方，只接收一个显式的“等差数列素数计数误差界”；
* Dirichlet GRH 的零点陈述单独定义，**不**作为全局公理，也不与误差界混为一谈。

## 为什么把两层分开

`DirichletGRH L` 只是 `L` 函数在临界带内的零点实部陈述。由它推出

    ψ(x; d, a) = x / φ(d) + O(√x log²(xd))

还需要显式公式等解析引理，本包没有形式化这条推导。因此本模块定义

    GRHPrimeErrorBound L E := DirichletGRH L → APPrimeErrorBound E

并把 `GRHPrimeErrorBound L E` 作为**显式前提**传入定理。这样：

* `#check` 能看到定理带有 `hGRH` 与解析桥前提；
* `#print axioms` 仍然只有标准公理，因为前提不是公理；
* 以后若上游给出显式公式，或改用 Bombieri–Vinogradov 型无条件平均估计，
  只需替换 `APPrimeErrorBound E` 的输入，分组与筛法部分不变。

## 与黎曼组的交接点

对固定的较小素因子 `r`，写 `p = N - r q`。筛条件 `d ∣ q` 与剩余类条件
完全对应（`r q ≤ N`）：

    d ∣ q  ⟺  p ≡ N (mod r d).

这就是 `dvd_iff_modEq`。因此黎曼组要估计的不是笼统的素数分布，而是
模数 `r d`、固定剩余类 `N`、窗口由 `r < q` 确定的等差数列素数计数。

## 范围说明

本模块给出的 `groupedWeight_le_of_apError` 只用了最粗的一步：放掉 `q` 的素性，
只数 `p`。它演示接口与误差记账，**不**声称优于固定 `105` 筛，也不声称
GRH 路线已经带来数量上的节省。带筛权的误差求和与两种估法的同口径比较
是下一步。
-/

namespace FormalDerivativeParity

open scoped BigOperators

/-- Dirichlet `L` 函数的 GRH 零点陈述（显式前提，不作为全局公理）。 -/
def DirichletGRH (L : (m : ℕ) → DirichletCharacter ℂ m → ℂ → ℂ) : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ (χ : DirichletCharacter ℂ m) (s : ℂ),
    0 < s.re → s.re < 1 → L m χ s = 0 → s.re = 1 / 2

/-- `p ≤ X` 且 `p ≡ a (mod m)` 的素数个数。 -/
noncomputable def apPrimeCount (m a X : ℕ) : ℕ :=
  ((Finset.range (X + 1)).filter (fun p => p.Prime ∧ p % m = a % m)).card

/-- 等差数列素数计数的显式误差界接口。 -/
def APPrimeErrorBound (E : ℕ → ℕ → ℝ) : Prop :=
  ∀ (m a X : ℕ), 0 < m → Nat.Coprime a m →
    (apPrimeCount m a X : ℝ) ≤ (X : ℝ) / (Nat.totient m : ℝ) + E X m

/-- 从 Dirichlet GRH 到等差数列误差界的解析桥（本包只作为显式前提）。 -/
def GRHPrimeErrorBound (L : (m : ℕ) → DirichletCharacter ℂ m → ℂ → ℂ)
    (E : ℕ → ℕ → ℝ) : Prop :=
  DirichletGRH L → APPrimeErrorBound E

/-- **交接引理**：在 `r q ≤ N` 时，`d ∣ q` 与 `N - r q ≡ N (mod r d)` 等价。 -/
theorem dvd_iff_modEq {N r d q : ℕ} (hr : 0 < r) (hq : r * q ≤ N) :
    d ∣ q ↔ (N - r * q) ≡ N [MOD r * d] := by
  rw [Nat.modEq_iff_dvd' (by omega : N - r * q ≤ N), Nat.sub_sub_self hq]
  exact (Nat.mul_dvd_mul_iff_left hr).symm

/-- 筛过 `d` 的有效项注入到模 `r d`、剩余类 `N` 的素数窗口。 -/
theorem filtered_validPairs_card_le_apPrimeCount {N r d : ℕ} (hr : r.Prime) :
    ((validPairs N r).filter (fun q => d ∣ q)).card ≤
      apPrimeCount (r * d) N (N - r * (r + 1)) := by
  classical
  set X := N - r * (r + 1) with hX
  have hmaps : ∀ q ∈ (validPairs N r).filter (fun q => d ∣ q),
      N - r * q ∈ (Finset.range (X + 1)).filter
        (fun p => p.Prime ∧ p % (r * d) = N % (r * d)) := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqv, hdq⟩ := hq
    rw [validPairs, Finset.mem_filter] at hqv
    obtain ⟨hqr, -, hpq⟩ := hqv
    rw [sieveRange, Finset.mem_Ioc] at hqr
    obtain ⟨hrq, -⟩ := hqr
    have hp2 : 2 ≤ N - r * q := hpq.two_le
    have hrqle : r * q ≤ N := by omega
    have hleX : N - r * q ≤ X := by
      have : r * (r + 1) ≤ r * q := Nat.mul_le_mul_left r hrq
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpq, ?_⟩
    have hmod : (N - r * q) ≡ N [MOD r * d] :=
      (dvd_iff_modEq hr.pos hrqle).mp hdq
    exact hmod
  have hinj : Set.InjOn (fun q => N - r * q) ((validPairs N r).filter (fun q => d ∣ q) : Set ℕ) := by
    intro q1 hq1 q2 hq2 heq
    rw [Finset.mem_coe] at hq1 hq2
    rw [Finset.mem_filter] at hq1 hq2
    obtain ⟨hq1v, -⟩ := hq1
    obtain ⟨hq2v, -⟩ := hq2
    rw [validPairs, Finset.mem_filter] at hq1v hq2v
    obtain ⟨-, -, hpq1⟩ := hq1v
    obtain ⟨-, -, hpq2⟩ := hq2v
    have h1 : 2 ≤ N - r * q1 := hpq1.two_le
    have h2 : 2 ≤ N - r * q2 := hpq2.two_le
    have hle1 : r * q1 ≤ N := by omega
    have hle2 : r * q2 ≤ N := by omega
    have heq' : r * q1 = r * q2 := by
      calc r * q1 = N - (N - r * q1) := (Nat.sub_sub_self hle1).symm
        _ = N - (N - r * q2) := by
            have : N - r * q1 = N - r * q2 := heq
            rw [this]
        _ = r * q2 := Nat.sub_sub_self hle2
    exact Nat.eq_of_mul_eq_mul_left hr.pos heq'
  exact Finset.card_le_card_of_injOn (fun q => N - r * q) hmaps hinj

/-- 未筛 `q` 的有效项数不超过对应剩余类的素数个数。 -/
theorem validPairs_card_le_apPrimeCount {N r : ℕ} (hr : r.Prime) :
    (validPairs N r).card ≤ apPrimeCount r N (N - r * (r + 1)) := by
  simpa using filtered_validPairs_card_le_apPrimeCount (N := N) (r := r) (d := 1) hr

/-- **条件性 `B_I` 上界**：给定等差数列素数计数的误差界 `E`，
把每个 `r` 组放掉 `q` 的素性后直接计数 `p`。

`r ∣ N` 时该组至多一项；`r ∤ N` 时用模 `r`、剩余类 `N` 的素数计数上界。
这是接口演示，不是最优筛；带筛权的版本留给下一步。 -/
theorem groupedWeight_le_of_apError (N R : ℕ) (E : ℕ → ℕ → ℝ)
    (hE : APPrimeErrorBound E) (_hR : 11 ≤ R) :
    groupedWeight N (primeInterval R) (fun _ => 1) ≤
      ∑ r ∈ primeInterval R,
        (if r ∣ N then 1
         else ((N - r * (r + 1) : ℕ) : ℝ) / (Nat.totient r : ℝ) +
           E (N - r * (r + 1)) r) := by
  classical
  rw [groupedWeight_one_eq_sum_validPairs N (primeInterval R) (by
    intro r hr
    exact (Finset.mem_filter.mp hr).2)]
  refine Finset.sum_le_sum ?_
  intro r hr
  have hrmem : r ∈ primeInterval R := hr
  rw [primeInterval, Finset.mem_filter] at hrmem
  obtain ⟨hrIco, hrprime⟩ := hrmem
  rw [Finset.mem_Ico] at hrIco
  obtain ⟨hrR, -⟩ := hrIco
  by_cases hdvd : r ∣ N
  · rw [ite_eq_left hdvd]
    have h1 : (validPairs N r).card ≤ 1 := validPairs_card_le_one_of_dvd hrprime hdvd
    exact_mod_cast h1
  · rw [ite_eq_right hdvd]
    have hcard : (validPairs N r).card ≤ apPrimeCount r N (N - r * (r + 1)) :=
      validPairs_card_le_apPrimeCount hrprime
    have hcop : Nat.Coprime N r := (hrprime.coprime_iff_not_dvd.mpr hdvd).symm
    have hbound := hE r N (N - r * (r + 1)) hrprime.pos hcop
    calc ((validPairs N r).card : ℝ)
        ≤ (apPrimeCount r N (N - r * (r + 1)) : ℝ) := by exact_mod_cast hcard
      _ ≤ ((N - r * (r + 1) : ℕ) : ℝ) / (Nat.totient r : ℝ) +
            E (N - r * (r + 1)) r := hbound

/-- **GRH 参数化版本**：显式接收 `hGRH` 与解析桥 `hbridge`，不声明全局公理。 -/
theorem groupedWeight_le_of_dirichletGRH
    (L : (m : ℕ) → DirichletCharacter ℂ m → ℂ → ℂ) (E : ℕ → ℕ → ℝ)
    (hGRH : DirichletGRH L) (hbridge : GRHPrimeErrorBound L E)
    (N R : ℕ) (hR : 11 ≤ R) :
    groupedWeight N (primeInterval R) (fun _ => 1) ≤
      ∑ r ∈ primeInterval R,
        (if r ∣ N then 1
         else ((N - r * (r + 1) : ℕ) : ℝ) / (Nat.totient r : ℝ) +
           E (N - r * (r + 1)) r) :=
  groupedWeight_le_of_apError N R E (hbridge hGRH) hR

/-! ### 带符号的类读数（Liouville / Möbius 接口）

普通 AP 误差界控制的是无符号素数计数。要读出 `G_N(-1)`，黎曼组需要的是
带乘法符号的类读数。下面把目标对象固定为

    Σ_{r∈I} Σ_{a∈A_r} Σ_{q ∈ J_r, q ≡ a (mod 105)} w(q) λ(N - r q).

`SignedAPErrorBound` 只是**前提**（模型主项与聚合误差），不是已证估计。
若改用 `μ`：`μ(q²) = 0` 而 `λ(q²) = 1`，平方项必须单列；平衡组 `r < q`
已经排除 `q = r`，但把类读数扩展到全部候选时不能省略这项修正。
-/

/-- 带符号的类读数：`q` 素、`q ≡ a (mod 105)`，权重 `w q`，符号 `λ(N - r q)`。 -/
noncomputable def liouvilleClassSum (N r a : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ (sieveRange N r).filter (fun q => q.Prime ∧ q % 105 = a),
    w q * (-1 : ℝ) ^ omega (N - r * q)

/-- 聚合的带符号类读数：先对剩余类求和，再对 `r ∈ I` 求和。 -/
noncomputable def signedAPSum (N R : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ r ∈ primeInterval R, ∑ a ∈ allowedClasses N r, liouvilleClassSum N r a w

/-- **带符号 AP 误差接口**：聚合读数与模型主项之差不超过 `E`。
黎曼组可用两种方式实例化：逐模数绝对误差，或先对 `(r, a)` 聚合再估计
总误差；后者才可能利用不同剩余类之间的抵消。 -/
def SignedAPErrorBound (N R : ℕ) (w : ℕ → ℝ) (M : ℕ → ℕ → ℝ) (E : ℝ) : Prop :=
  |signedAPSum N R w -
      ∑ r ∈ primeInterval R, ∑ a ∈ allowedClasses N r, M r a| ≤ E

/-- 在有效项上 `N - r q` 是素数，故 `λ(N - r q) = -1`：带符号类读数退化为
负的类计数，不携带额外的符号信息。这解释了为什么“只用整除条件与非负权重”
不能从 `G_N(1)` 读出 `G_N(-1)`；符号输入必须来自未被 `validPairs` 截断的
候选，或其他乘法奇偶结构。 -/
theorem liouvilleClassSum_validPairs (N r a : ℕ) (w : ℕ → ℝ) :
    (∑ q ∈ (validPairs N r).filter (fun q => q % 105 = a),
        w q * (-1 : ℝ) ^ omega (N - r * q)) =
      -(∑ q ∈ (validPairs N r).filter (fun q => q % 105 = a), w q) := by
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_filter] at hq
  obtain ⟨hqv, -⟩ := hq
  rw [validPairs, Finset.mem_filter] at hqv
  obtain ⟨-, -, hpqprime⟩ := hqv
  have h1 : omega (N - r * q) = 1 := omega_eq_one_iff.mpr hpqprime
  rw [h1]
  ring

end FormalDerivativeParity
