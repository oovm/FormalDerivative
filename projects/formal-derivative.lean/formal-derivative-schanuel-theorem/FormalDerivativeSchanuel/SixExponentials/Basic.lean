import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.MonoidAlgebra.Basic

import FormalDerivative.Algebra.MonoidAlgebra

/-!
# 六指数定理：形式权导子与函数实现

本文件是实六指数定理形式化的第一个逻辑块。它只建立乘法格
\(G=\mathbb Z^2\) 上的形式权导子与实指数函数实现之间的对应：

* 形式侧：符号 \([m]\) 取权重 \(\ell(m)=m_1x_1+m_2x_2\)，权导子
  \(D_\ell[m]=\ell(m)[m]\)；
* 函数侧：\([m]\mapsto F_m(t)=e^{\ell(m)t}\)，满足
  \(F_mF_n=F_{m+n}\) 与 \(F_m'=\ell(m)F_m\)。

它不包含零点计数、范数下界或插值上界；那些是后续逻辑块。
-/

namespace FormalDerivativeSchanuel
namespace SixExponentials

open FormalDerivative

/-- 频率向量：\(\ell(m)=m_1x_1+m_2x_2\)。 -/
def freq (x : ℝ × ℝ) (m : ℤ × ℤ) : ℝ :=
  (m.1 : ℝ) * x.1 + (m.2 : ℝ) * x.2

/-- 乘法符号 \([m]\) 的实函数实现 \(F_m(t)=e^{\ell(m)t}\)。 -/
noncomputable def funOf (x : ℝ × ℝ) (m : ℤ × ℤ) : ℝ → ℝ :=
  fun t => Real.exp (freq x m * t)

/-- 乘法合成对应函数乘法：\(F_{m+n}=F_mF_n\)。 -/
theorem funOf_add (x : ℝ × ℝ) (m n : ℤ × ℤ) :
    funOf x (m + n) = funOf x m * funOf x n := by
  have h : freq x (m + n) = freq x m + freq x n := by
    simp [freq, Prod.fst_add, Prod.snd_add]
    ring
  funext t
  simp [funOf, h, add_mul, Real.exp_add]

/-- 函数实现的导数：\(F_m'=\ell(m)F_m\)。 -/
theorem hasDerivAt_funOf (x : ℝ × ℝ) (m : ℤ × ℤ) (t : ℝ) :
    HasDerivAt (funOf x m) (freq x m * funOf x m t) t := by
  have h : HasDerivAt (fun t : ℝ => freq x m * t) (freq x m) t := by
    simpa using (hasDerivAt_id t).const_mul (freq x m)
  have h' : HasDerivAt (fun t : ℝ => Real.exp (freq x m * t))
      (Real.exp (freq x m * t) * freq x m) t := h.exp
  have h'' : HasDerivAt (fun t : ℝ => Real.exp (freq x m * t))
      (freq x m * Real.exp (freq x m * t)) t := by
    convert h' using 1
    ring
  change HasDerivAt (fun t : ℝ => Real.exp (freq x m * t))
    (freq x m * Real.exp (freq x m * t)) t
  exact h''

/-- 形式权重 \(\ell\)，定义在乘法格 \(G=\mathbb Z^2\) 上。 -/
noncomputable def weight (x : ℝ × ℝ) (m : Multiplicative (ℤ × ℤ)) : ℝ :=
  freq x (Multiplicative.toAdd m)

/-- 权重对乘法可加。 -/
theorem weight_mul (x : ℝ × ℝ) (m n : Multiplicative (ℤ × ℤ)) :
    weight x (m * n) = weight x m + weight x n := by
  simp only [weight, toAdd_mul, Prod.fst_add, Prod.snd_add, freq, Int.cast_add]
  ring

/-- 乘法格代数上的形式权导子 \(D_\ell[m]=\ell(m)[m]\)。 -/
noncomputable def formalD (x : ℝ × ℝ) :
    MonoidAlgebra ℝ (Multiplicative (ℤ × ℤ)) →ₗ[ℝ]
      MonoidAlgebra ℝ (Multiplicative (ℤ × ℤ)) :=
  weightedDerivation (weight x)

/-- 形式权导子在基向量上的取值。 -/
theorem formalD_single (x : ℝ × ℝ) (m : Multiplicative (ℤ × ℤ)) (r : ℝ) :
    formalD x (MonoidAlgebra.single m r) =
      MonoidAlgebra.single m (r * weight x m) :=
  weightedDerivation_single (weight x) m r

/-- 乘法格到实函数乘法的幺半群同态。 -/
noncomputable def funHom (x : ℝ × ℝ) :
    Multiplicative (ℤ × ℤ) →* (ℝ → ℝ) where
  toFun m := funOf x (Multiplicative.toAdd m)
  map_one' := by
    funext t
    simp [funOf, freq]
  map_mul' m n := by
    funext t
    simpa [funOf, freq, Prod.fst_add, Prod.snd_add, add_mul, Real.exp_add]
      using congrFun (funOf_add x (Multiplicative.toAdd m)
        (Multiplicative.toAdd n)) t

/-- 由函数实现诱导的代数同态。 -/
noncomputable def realize (x : ℝ × ℝ) :
    MonoidAlgebra ℝ (Multiplicative (ℤ × ℤ)) →ₐ[ℝ] (ℝ → ℝ) :=
  MonoidAlgebra.lift ℝ (ℝ → ℝ) (Multiplicative (ℤ × ℤ)) (funHom x)

/-- 基向量在函数实现下的取值。 -/
@[simp]
theorem realize_of (x : ℝ × ℝ) (m : Multiplicative (ℤ × ℤ)) :
    realize x (MonoidAlgebra.of ℝ (Multiplicative (ℤ × ℤ)) m) =
      funOf x (Multiplicative.toAdd m) := by
  simp [realize, funHom]

/-- 基向量的函数实现的导数等于权重的标量乘法。 -/
theorem deriv_realize_single (x : ℝ × ℝ) (m : Multiplicative (ℤ × ℤ)) (t : ℝ) :
    deriv (fun s => realize x
      (MonoidAlgebra.single m (1 : ℝ)) s) t =
      weight x m * funOf x (Multiplicative.toAdd m) t := by
  have hsingle : (fun s => realize x
      (MonoidAlgebra.single m (1 : ℝ)) s) = funOf x (Multiplicative.toAdd m) := by
    funext s
    simp [realize, MonoidAlgebra.lift_single, funHom]
  rw [hsingle]
  rw [(hasDerivAt_funOf x (Multiplicative.toAdd m) t).deriv]
  rfl

end SixExponentials
end FormalDerivativeSchanuel
