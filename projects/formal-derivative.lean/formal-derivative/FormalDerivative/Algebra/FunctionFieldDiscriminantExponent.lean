import FormalDerivative.Algebra.FunctionFieldDifferentRelNorm
import FormalDerivative.Algebra.FunctionFieldRelNormFactorization

/-!
# 单原素情形：判别式重数 = different 次数

把 T35（单原素范数–判别式桥 `relNorm(𝔇) = (discA)`）与 T37
（`v_p(N(I)) = ∑_{P|p} f_P·v_P(I)`）组合，得到单原素情形下第一座桥的
**指数形式**：

`v_p(discA) = ∑_{P | p} f_P · v_P(𝔇)`，

其中 `p` 是 `F[X]` 的极大理想，`f_P` 是惯性次数，`v_P(𝔇)` 是分歧重数
（`differentExponent`）。这正是「迹配对行列式与 different 次数一致」的
逐素指数版本。
-/

namespace FormalDerivative

open scoped Polynomial RatFunc nonZeroDivisors
open Polynomial FunctionField

noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- **单原素情形的指数桥**：对 `θ` 的幂基，
`v_p(discA) = ∑_{P | p} f_P · v_P(𝔇)`。 -/
theorem multiplicity_discA_eq_sum
    (θ : ringOfIntegers F K)
    (hmon : (Algebra.adjoin F[X] {θ} : Subalgebra F[X] (ringOfIntegers F K)) = ⊤)
    (hmono : Algebra.adjoin F⟮X⟯ {(θ : K)} = ⊤)
    (p : Ideal F[X]) [p.IsMaximal] (hp : p ≠ ⊥) :
    (let pbA : PowerBasis F[X] (ringOfIntegers F K) :=
        PowerBasis.ofAdjoinEqTop' (hx := IsIntegralClosure.isIntegral F[X] K θ) hmon
     multiplicity p (Ideal.span {discA F K (Fin pbA.dim) pbA.basis}) =
       ∑ P : p.primesOver (ringOfIntegers F K),
         (P : Ideal (ringOfIntegers F K)).inertiaDeg F[X] *
           differentExponent F K
             ⟨(P : Ideal (ringOfIntegers F K)), P.2.1,
               Ideal.ne_bot_of_mem_primesOver hp P.2⟩) := by
  classical
  -- T35：`relNorm(𝔇) = (discA)`（幂基）
  have h35 := relNorm_differentIdeal_eq_span_discA_powerBasis F K θ hmon hmono
  dsimp only at h35
  -- T37：`v_p(relNorm(𝔇)) = ∑ f_P·v_P(𝔇)`
  have h37 := multiplicity_relNorm_differentIdeal_eq_sum (F := F) (K := K) p hp
  rw [← h37, h35]

end

end FormalDerivative
