import FormalDerivativeRiemann.KummerThreePointZeta

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三点覆盖：zeta 系数的逐层点数解释（逻辑块 K3）

`ZKser` 的系数 `N_r` 由 Euler 系数定义。本文件证明：对任意满足
`#K = #k^r` 的有限扩域 `K/k`，仿射点数恰为

`#{(x,y) ∈ K² : y^m = x(x−1)} = N_r − 1`，

即 `N_r` 是**射影**点数（`+1` 为无穷远点 `(1:0:0)`）。
证明直接用 G5c 的点数误差公式
`N_aff − #K = Σ_{φ≠1} BQ(kummerRes φ D) r`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}
variable [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- **逐层仿射点数 = `N_r − 1`**。 -/
theorem NaffK_eq_NK {r : ℕ} (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m)
    (hcard : Fintype.card K = Fintype.card k ^ r) (hr : 1 ≤ r) :
    (NaffK (F := K) m
        ((Polynomial.X * (Polynomial.X - 1) : k[X]).map (algebraMap k K)) : ℂ)
      = NK (k := k) (m := m) r - 1 := by
  have h := kummer_pointError_eq_sum_BQ (k := k) (K := K) (m := m)
    (Polynomial.X * (Polynomial.X - 1) : k[X]) hm hm0 hr hcard
  have hK : (Fintype.card K : ℂ) = (Fintype.card k : ℂ) ^ r := by
    rw [hcard]
    push_cast
    ring
  rw [NK, sK]
  rw [show (Fintype.card k : ℂ) ^ r + 1
        + ∑ φ ∈ (Finset.univ : Finset (Xm k m)).erase (oneXm k m),
            BQ (kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X])) r - 1
      = (Fintype.card k : ℂ) ^ r
        + ∑ φ ∈ (Finset.univ : Finset (Xm k m)).erase (oneXm k m),
            BQ (kummerRes φ.1 (Polynomial.X * (Polynomial.X - 1) : k[X])) r from by ring]
  rw [hK] at h
  linear_combination h

end Kummer
end FormalDerivativeRiemann
