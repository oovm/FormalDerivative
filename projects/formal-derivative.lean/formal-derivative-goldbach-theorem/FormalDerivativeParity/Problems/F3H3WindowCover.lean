import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Defs
import FormalDerivativeParity.Problems.F3H3CoverA0
import FormalDerivativeParity.Problems.F3H3CoverA1
import FormalDerivativeParity.Problems.F3H3CoverA2

/-!
# $(8,9)$ 窗口完整覆盖

汇总三组（$a=0,1,2$）的 27 个目标证书。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- **$(8,9)$ 窗口完整覆盖**：每个首一三次目标 $H$ 的立方都有双不可约表示。 -/
theorem window8_9_complete (a b c : ZMod 3) :
    ∃ P Q : (ZMod 3)[X],
      P.Monic ∧ P.natDegree = 8 ∧ Irreducible P ∧
      Q.Monic ∧ Q.natDegree = 9 ∧ Irreducible Q ∧
      P + Q = (X ^ 3 + C a * X ^ 2 + C b * X + C c) ^ 3 := by
  fin_cases a <;> fin_cases b <;> fin_cases c
  exacts [
    cover_000,
    cover_001,
    cover_002,
    cover_010,
    cover_011,
    cover_012,
    cover_020,
    cover_021,
    cover_022,
    cover_100,
    cover_101,
    cover_102,
    cover_110,
    cover_111,
    cover_112,
    cover_120,
    cover_121,
    cover_122,
    cover_200,
    cover_201,
    cover_202,
    cover_210,
    cover_211,
    cover_212,
    cover_220,
    cover_221,
    cover_222]

end FormalDerivativeParity
