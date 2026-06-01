import FormalDerivativeRiemann.KummerCubicRHGenAll
import FormalDerivativeRiemann.KummerThreePointGeneralZeta
import FormalDerivativeRiemann.KummerCubicZetaMonicSq

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三次 Kummer 曲线 `y³ = D(x)` 的 ζ 函数 Riemann 假设（逻辑块 S40）

S38 给出每个非平凡三次特征 `φ ≠ 1` 的 L 多项式 `LpolyGenR φ D d` 的零点都在
`‖u‖² = q⁻¹`。对 Kummer 覆盖 `y³ = D(x)`（`3 ∤ deg D`、`D` 首一平方自由），
在**底域含有非平凡三次特征**（`3 ∣ q−1`）时，其 ζ 函数的非平凡分子为
全部非平凡三次特征 L 因子之积：

`Z(u) = ∏_{φ≠1} L_φ(u) / ((1−u)(1−qu))`

（与 S39/S7b 的 `ZKserG_eq_ratio_monic_of_mod(_sq)` 闭式一致：`ZKserG` 的
分子即 `LKserGenR`，几何因子给出两个极点）。

**适用范围警告（S47 修正）**：当 `q ≡ 2 (mod 3)` 时底域没有非平凡三次特征，
下面的乘积为空，**不是**曲线 ζ 的分子；它在二次扩域层会漏掉特征贡献。
此时必须使用 `KummerCubicNonSplit` / `KummerCubicEvenLayer` 的逐层点数：
奇数层误差为 `0`，偶数层误差由 `F_{q²}` 上的两个特征给出。
下面的零点蕴含式对空乘积仍然成立，但不能单独当作该曲线的 ζ-RH。

* `cubicKummerZetaFun_eq_zero_iff`：`Z(u) = 0`（`u` 非极点）⇔ 分子为零；
* **`cubicKummer_zeta_zero_RH`**：`Z(u) = 0` ⇒ `‖u‖² = q⁻¹`；
* **`cubicKummer_zeta_critical_line`**：`u = q^{-s}` 为零点 ⇒ `Re s = 1/2`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial PowerSeries Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 三次 Kummer 曲线 `y³ = D(x)` 的 ζ 函数（有理函数形式）。 -/
noncomputable def cubicKummerZetaFun (D : k[X]) (d : ℕ) (u : ℂ) : ℂ :=
  (∏ φ ∈ sK (k := k) (m := 3), (LpolyGenR φ D d).eval u)
    / ((1 - u) * (1 - (Fintype.card k : ℂ) * u))

/-- `Z(u) = 0`（`u` 非极点）⇔ 非平凡 L 因子之积为零。 -/
theorem cubicKummerZetaFun_eq_zero_iff {D : k[X]} {d : ℕ} {u : ℂ}
    (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1) :
    cubicKummerZetaFun (k := k) D d u = 0
      ↔ (∏ φ ∈ sK (k := k) (m := 3), (LpolyGenR φ D d).eval u) = 0 := by
  unfold cubicKummerZetaFun
  have hden : ((1 - u) * (1 - (Fintype.card k : ℂ) * u)) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr ?_)
    intro h
    exact huq (by linear_combination -h)
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hden
  · intro h
    exact Or.inl h

/-- **三次 Kummer 曲线的 ζ 函数 Riemann 假设**：`Z(u) = 0`（`u` 非极点）⇒
`‖u‖² = q⁻¹`。 -/
theorem cubicKummer_zeta_zero_RH {D : k[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : cubicKummerZetaFun (k := k) D d u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hprod := (cubicKummerZetaFun_eq_zero_iff (k := k) hu huq).mp hZ
  obtain ⟨φ, hφs, hφ0⟩ := Finset.prod_eq_zero_iff.mp hprod
  rw [sK, Finset.mem_erase] at hφs
  obtain ⟨hne, -⟩ := hφs
  have hφ1 : φ.1 ≠ 1 := fun h1 => hne (Subtype.ext h1)
  exact LpolyGenR_root_normSq_cubic_squarefree_all p hD hdeg hd2 hdmod hp3 hsf hφ1 hφ0

/-- **ζ 函数形式的临界线**：`u = q^{-s}` 是 `Z` 的零点（非极点）⇒ `Re s = 1/2`。 -/
theorem cubicKummer_zeta_critical_line {D : k[X]} {d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP k p]
    (hD : D.Monic) (hdeg : D.natDegree = d) (hd2 : 2 ≤ d) (hdmod : d % 3 ≠ 0)
    (hp3 : p % 3 ≠ 0) (hsf : Squarefree D)
    {u s : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : cubicKummerZetaFun (k := k) D d u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) :
    s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (cubicKummer_zeta_zero_RH p hD hdeg hd2 hdmod hp3 hsf hu huq hZ) hs

end Kummer
end FormalDerivativeRiemann
