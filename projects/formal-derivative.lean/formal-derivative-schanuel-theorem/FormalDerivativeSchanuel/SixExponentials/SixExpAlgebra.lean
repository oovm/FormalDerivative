import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Analysis.Complex.Basic
import FormalDerivativeSchanuel.SixExponentials.ExpProduct

/-!
# 六指数定理：乘积恒等式与代数整数性

第二十二个逻辑块：

* 把实指数乘积恒等式搬到复嵌入中：环同态 `ι` 把
  `∏ α_{ij}^{m_i n_j}` 送到 `exp((∑ m_i x_i)(∑ n_j y_j))`；
* 六个代数整数的单项式乘积仍是代数整数；
* 统一清分母后的 `γ = A^{E_0-∑} ∏ β_{ij}^{m_i n_j}` 是代数整数。
-/

open Finset

namespace FormalDerivativeSchanuel
namespace SixExponentials

/-- 复化后的指数乘积恒等式。 -/
theorem complex_exp_freq_mul_node (x : Fin 2 → ℝ) (y : Fin 3 → ℝ)
    (m : Fin 2 → ℕ) (n : Fin 3 → ℕ) :
    ((Real.exp ((∑ i : Fin 2, (m i : ℝ) * x i) *
      (∑ j : Fin 3, (n j : ℝ) * y j)) : ℝ) : ℂ) =
      ∏ i : Fin 2, ∏ j : Fin 3,
        ((Real.exp (x i * y j) : ℝ) : ℂ) ^ (m i * n j) := by
  rw [exp_freq_mul_node]
  push_cast
  rfl

/-- 环同态把单项式乘积送到指数值。 -/
theorem map_prod_pow_exp {E : Type*} [CommRing E] (ι : E →+* ℂ)
    (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) (α : Fin 2 → Fin 3 → E)
    (hα : ∀ i j, ι (α i j) = ((Real.exp (x i * y j) : ℝ) : ℂ))
    (m : Fin 2 → ℕ) (n : Fin 3 → ℕ) :
    ι (∏ i : Fin 2, ∏ j : Fin 3, α i j ^ (m i * n j)) =
      ((Real.exp ((∑ i : Fin 2, (m i : ℝ) * x i) *
        (∑ j : Fin 3, (n j : ℝ) * y j)) : ℝ) : ℂ) := by
  rw [map_prod]
  simp only [map_prod, map_pow, hα]
  exact (complex_exp_freq_mul_node x y m n).symm

/-- 有限乘积保持代数整数性。 -/
theorem isIntegral_finset_prod {ι E : Type*} [CommRing E] [Fintype ι]
    (f : ι → E) (h : ∀ i, IsIntegral ℤ (f i)) :
    IsIntegral ℤ (∏ i, f i) := by
  have h' := IsIntegral.multiset_prod (s := (Finset.univ.val.map f)) (R := ℤ) ?_
  · simpa using h'
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact h i

/-- 代数整数的单项式乘积仍是代数整数。 -/
theorem isIntegral_prod_pow_of_integral {E : Type*} [CommRing E]
    (b : Fin 2 → Fin 3 → E) (hb : ∀ i j, IsIntegral ℤ (b i j))
    (m : Fin 2 → ℕ) (n : Fin 3 → ℕ) :
    IsIntegral ℤ (∏ i : Fin 2, ∏ j : Fin 3, b i j ^ (m i * n j)) := by
  refine isIntegral_finset_prod (fun i : Fin 2 =>
    ∏ j : Fin 3, b i j ^ (m i * n j)) ?_
  intro i
  refine isIntegral_finset_prod (fun j : Fin 3 => b i j ^ (m i * n j)) ?_
  intro j
  exact IsIntegral.pow (hb i j) _

/-- 统一清分母后的元素 `A^{E_0-∑} ∏ β^{m_in_j}` 是代数整数。 -/
theorem isIntegral_gamma {E : Type*} [CommRing E] (A : ℕ) (E0 : ℕ)
    (b : Fin 2 → Fin 3 → E) (hb : ∀ i j, IsIntegral ℤ (b i j))
    (m : Fin 2 → ℕ) (n : Fin 3 → ℕ)
    (_hle : ∑ i : Fin 2, ∑ j : Fin 3, m i * n j ≤ E0) :
    IsIntegral ℤ ((A : E) ^ (E0 - ∑ i : Fin 2, ∑ j : Fin 3, m i * n j) *
      ∏ i : Fin 2, ∏ j : Fin 3, b i j ^ (m i * n j)) := by
  refine IsIntegral.mul ?_ (isIntegral_prod_pow_of_integral b hb m n)
  have hA : IsIntegral ℤ ((A : ℤ) : E) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := E) (x := (A : ℤ))
  have := IsIntegral.pow hA (E0 - ∑ i : Fin 2, ∑ j : Fin 3, m i * n j)
  simpa using this

end SixExponentials
end FormalDerivativeSchanuel
