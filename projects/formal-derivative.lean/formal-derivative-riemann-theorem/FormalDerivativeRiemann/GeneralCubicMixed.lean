import FormalDerivativeRiemann.GeneralCubicChar
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 混合三次模的特征因子分解

设 `f = (X-c)·g`，其中 `g` 是首一二次多项式。对首一二次 `P`，本文件证明

`χ_f(P) = η(P(c)) · χ_g(P)`。

证明：`Res(P,(X-c)g) = Res(P,X-c)·Res(P,g)`（`resultant_mul_right`），
`Res(P,X-c)=P(c)`（`resultant_X_sub_C_right`，次数为偶抵消符号），
而 `χ_g(P)=η(Res(P,g))`。

这为混合情形把 `A_2` 归约为 `k × k(γ)` 上的仿射平面特征和铺路。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 混合分解下首一二次式的特征因子分解。 -/
theorem chiResC_mixed_factor (c : k) (g P : k[X]) (hg : g.Monic)
    (hdeg : g.natDegree = 2) (hP : P.Monic) (hdegP : P.natDegree = 2) :
    chiResC ((X - C c) * g) P = etaC k (P.eval c) * chiResC g P := by
  classical
  unfold chiResC chiRes
  have hmul : P.resultant ((X - C c) * g) = P.resultant (X - C c) * P.resultant g := by
    have h := resultant_mul_right (f := P) (g₁ := X - C c) (g₂ := g) (m := 2)
      (by rw [hdegP])
    rw [natDegree_X_sub_C, hdeg] at h
    rw [show ((X - C c : k[X]) * g).natDegree = 1 + 2 by
        rw [(monic_X_sub_C c).natDegree_mul hg, natDegree_X_sub_C, hdeg],
      show (X - C c : k[X]).natDegree = 1 from natDegree_X_sub_C c,
      show g.natDegree = 2 from hdeg,
      show P.natDegree = 2 from hdegP]
    exact h
  have hxc : P.resultant (X - C c) = P.eval c := by
    have h := resultant_X_sub_C_right (f := P) (r := c) (m := 2) (by rw [hdegP])
    simpa [hdegP] using h
  rw [hmul, map_mul, hxc, etaC_apply]
  push_cast
  ring

/-- **混合情形的 `A_2` 归约**：`A_2` 是 `k²` 上
`η(P(c))·χ_g(P)` 的和。 -/
theorem AQ_two_mixed_factor (c : k) (g : k[X]) (hg : g.Monic) (hdeg : g.natDegree = 2) :
    AQ (chiResC ((X - C c) * g)) 2
      = ∑ a : Fin 2 → k,
          etaC k ((monicOfG 2 a).eval c) * chiResC g (monicOfG 2 a) := by
  classical
  rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective 2 h)]
  exact Finset.sum_congr rfl (fun a _ => chiResC_mixed_factor c g (monicOfG 2 a) hg hdeg
    (monic_monicOfG 2 a) (natDegree_monicOfG 2 a))

end FormalDerivativeRiemann
