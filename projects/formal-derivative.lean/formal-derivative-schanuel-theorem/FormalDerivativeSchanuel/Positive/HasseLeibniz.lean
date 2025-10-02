import Mathlib.Algebra.Polynomial.HasseDeriv

import FormalDerivativeSchanuel.Positive.Hasse

/-!
# Hasse 导数的 Leibniz 法则与系数扭转交换性（25 号 · 跨特征验收·代数引擎）

蓝图为跨特征验收指定了两个代数工具：

* **高阶乘积法则**：`∂⁽ᵏ⁾(fg) = Σ_{i+j=k} ∂⁽ⁱ⁾f · ∂⁽ʲ⁾g`；
* **系数扭转交换性**：Hasse 导数与系数环同态交换，故与 Frobenius 扭转兼容。

本文件把自建的组合式定义 `hasse` 接到 mathlib 的 `Polynomial.hasseDeriv`
（两者系数公式相同），并直接转交其 Leibniz 法则与 `map` 交换律。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive

open Polynomial

variable {R : Type*} [CommSemiring R]

/-- 自定义 Hasse 导数与 mathlib `Polynomial.hasseDeriv` 一致（同一系数公式）。 -/
theorem hasse_eq_hasseDeriv (j : ℕ) (f : Polynomial R) :
    hasse j f = f.hasseDeriv j := by
  ext m
  rw [coeff_hasse, Polynomial.hasseDeriv_coeff]

/-- **高阶乘积法则（Leibniz）**：
`∂⁽ᵏ⁾(f·g) = Σ_{i+j=k} ∂⁽ⁱ⁾f · ∂⁽ʲ⁾g`。 -/
theorem hasse_mul (k : ℕ) (f g : Polynomial R) :
    hasse k (f * g) = ∑ ij ∈ Finset.antidiagonal k, hasse ij.1 f * hasse ij.2 g := by
  simp only [hasse_eq_hasseDeriv]
  exact Polynomial.hasseDeriv_mul k f g

/-- **系数扭转交换性**：`∂⁽ᵏ⁾(φ(f)) = φ(∂⁽ᵏ⁾f)`，`φ` 为系数环同态。

取 `φ` 为 Frobenius 时，这就是 Hasse 导数与 Frobenius 扭转的交换性。 -/
theorem hasse_map {S : Type*} [CommSemiring S] (φ : R →+* S) (k : ℕ)
    (f : Polynomial R) :
    hasse k (f.map φ) = (hasse k f).map φ := by
  rw [hasse_eq_hasseDeriv, hasse_eq_hasseDeriv, Polynomial.hasseDeriv_map]

end Positive
end FormalDerivativeSchanuel
