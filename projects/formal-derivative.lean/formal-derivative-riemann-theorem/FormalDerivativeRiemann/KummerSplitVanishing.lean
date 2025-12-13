import FormalDerivativeRiemann.KummerPointBridge

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 分裂情形的结构引理（逻辑块 S1）

设 `D = ∏_{a ∈ s} (X − a)`（`s` 是 `k` 中互不相同的根，`r = |s|`）。本块给出

* `resultant_prod_X_sub_C`：首一 `f` 满足
  `Res(f, D) = (−1)^{deg f · r} ∏_{a∈s} f(a)`；
* `kummerChar_resultant_prod`：扭特征读数分解为
  `φ(Res) = φ((−1)^{deg f·r}) · ∏_{a∈s} φ(f(a))`。

下一块把 `Σ_{首一 f, deg n} ∏_a φ(f(a))` 用除法分解为
`q^{n−r}·∏_a (Σ_x φ(x))`（`n ≥ r`），从而 `A_n = 0`。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **结式按线性因子展开**：
`Res(f, ∏_{a∈s}(X−a)) = (−1)^{deg f·|s|} · ∏_{a∈s} f(a)`。 -/
theorem resultant_prod_X_sub_C {s : Finset k} {f : k[X]} (hf : f.Monic) :
    f.resultant (∏ a ∈ s, (Polynomial.X - Polynomial.C a))
      = (-1) ^ (f.natDegree * s.card) * ∏ a ∈ s, f.eval a := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Polynomial.resultant_prod_right (∅ : Finset k) f
      (fun a => Polynomial.X - Polynomial.C a) f.natDegree le_rfl (by simp)]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hXa : (Polynomial.X - Polynomial.C a : k[X]) ≠ 0 :=
      (Polynomial.monic_X_sub_C a).ne_zero
    have hP0 : (∏ b ∈ s, (Polynomial.X - Polynomial.C b) : k[X]) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr ?_
      intro b _
      exact (Polynomial.monic_X_sub_C b).ne_zero
    rw [natDegree_mul hXa hP0,
      Polynomial.resultant_mul_right f (Polynomial.X - Polynomial.C a)
        (∏ b ∈ s, (Polynomial.X - Polynomial.C b)) f.natDegree le_rfl,
      Polynomial.natDegree_X_sub_C,
      Polynomial.resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := a) le_rfl,
      ih,
      Finset.prod_insert ha]
    have hsign : (-1 : k) ^ f.natDegree * (-1 : k) ^ (f.natDegree * s.card)
        = (-1 : k) ^ (f.natDegree * (s.card + 1)) := by
      rw [← pow_add, Nat.mul_succ]
      congr 1
      omega
    calc (-1 : k) ^ f.natDegree * f.eval a
          * ((-1 : k) ^ (f.natDegree * s.card) * ∏ b ∈ s, f.eval b)
        = ((-1 : k) ^ f.natDegree * (-1 : k) ^ (f.natDegree * s.card))
            * (f.eval a * ∏ b ∈ s, f.eval b) := by ring
      _ = (-1 : k) ^ (f.natDegree * (s.card + 1))
            * (f.eval a * ∏ b ∈ s, f.eval b) := by rw [hsign]

/-- **扭特征读数的结式分解**。 -/
theorem kummerChar_resultant_prod {s : Finset k} (φ : MulChar kˣ ℂ)
    {D : k[X]} (hD : D = ∏ a ∈ s, (Polynomial.X - Polynomial.C a))
    {f : k[X]} (hf : f.Monic) :
    kummerChar φ (f.resultant D)
      = kummerChar φ ((-1) ^ (f.natDegree * s.card)) * ∏ a ∈ s, kummerChar φ (f.eval a) := by
  classical
  rw [hD, resultant_prod_X_sub_C hf, map_mul, map_pow, map_prod]

end Kummer
end FormalDerivativeRiemann
