import FormalDerivativeRiemann.KummerFrobAQ
import FormalDerivativeRiemann.KummerPointTowerGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `F_{q²}` 上两个三次特征的 L 多项式相同（逻辑块 S55）

取相对 Frobenius `σ = frobeniusAlgEquivOfAlgebraic F K₂`：

* `σ(x)=x^q`（`q=#F`）；
* `σ` 固定 `algebraMap F K₂` 的像，故 `D.mapσ=D`。

由 S54 的 `AQ_eq_of_map_ringEquiv_pow` 与 S52 的 `ψ^q=ψ²`，得

`AQ_ψ(n)=AQ_{ψ²}(n)`、`L_ψ(u)=L_{ψ²}(u)`。

因此 S50 的乘积 `∏ψ≠1 Lψ(u²)` 实际上是 `Lψ(u²)^2`；
真实底域分子应取其中一个因子（次数 `d−1`，而非 `2(d−1)`）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- `K₂=F_{q²}` 的相对 Frobenius。 -/
noncomputable def frobK2 (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [Fact p.Prime] [CharP F p] :
    FiniteField.Extension F p 2 ≃+* FiniteField.Extension F p 2 :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic F (FiniteField.Extension F p 2)).toRingEquiv

/-- 相对 Frobenius 的幂公式：`σ x = x^q`。 -/
theorem frobK2_apply (x : FiniteField.Extension F p 2) :
    frobK2 F p x = x ^ Fintype.card F := by
  have h := FiniteField.coe_frobeniusAlgEquivOfAlgebraic (K := F)
    (L := FiniteField.Extension F p 2)
  exact congrFun h x

/-- 相对 Frobenius 固定来自底域的多项式。 -/
theorem map_frobK2_map (D : F[X]) :
    (D.map (algebraMap F (FiniteField.Extension F p 2))).map (frobK2 F p).toRingHom
      = D.map (algebraMap F (FiniteField.Extension F p 2)) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext (fun c =>
    (FiniteField.frobeniusAlgEquivOfAlgebraic F
      (FiniteField.Extension F p 2)).commutes c)

/-- **AQ 相同**：`AQ_ψ(n)=AQ_{ψ²}(n)`。 -/
theorem AQ_eq_sq_of_nonSplit {D : F[X]} (hq : Fintype.card F % 3 = 2)
    (ψ : Xm (FiniteField.Extension F p 2) 3) (n : ℕ) :
    AQ (kummerRes ψ.1 (D.map (algebraMap F (FiniteField.Extension F p 2)))) n
      = AQ (kummerRes (ψ.1 ^ 2)
          (D.map (algebraMap F (FiniteField.Extension F p 2)))) n := by
  have hq0 : Fintype.card F ≠ 0 := Fintype.card_ne_zero
  have h := AQ_eq_of_map_ringEquiv_pow (σ := frobK2 F p) (t := Fintype.card F) hq0
    (frobK2_apply (p := p)) (hD := map_frobK2_map (p := p) D) ψ.1 n
  rw [Xm_pow_card_eq_sq hq] at h
  exact h

/-- 把 `ψ²` 视为 `Xm K₂ 3` 的元素。 -/
noncomputable def XmSq (ψ : Xm (FiniteField.Extension F p 2) 3) :
    Xm (FiniteField.Extension F p 2) 3 :=
  ⟨ψ.1 ^ 2, by
    change (ψ.1 ^ 2) ^ 3 = 1
    rw [← pow_mul, show 2 * 3 = 3 * 2 by norm_num, pow_mul, ψ.2, one_pow]⟩

/-- **两个非平凡特征的 L 多项式相同**：`Lψ = Lψ²`。 -/
theorem LpolyGenR_eq_sq_of_nonSplit {D : F[X]} {d : ℕ}
    (hq : Fintype.card F % 3 = 2)
    (ψ : Xm (FiniteField.Extension F p 2) 3) :
    LpolyGenR ψ (D.map (algebraMap F (FiniteField.Extension F p 2))) d
      = LpolyGenR (XmSq ψ) (D.map (algebraMap F (FiniteField.Extension F p 2))) d := by
  apply Polynomial.ext
  intro n
  rw [coeff_LpolyGenR, coeff_LpolyGenR]
  by_cases hn : n < d
  · simp only [hn, if_true]
    exact AQ_eq_sq_of_nonSplit (p := p) hq ψ n
  · simp only [hn, if_false]

end Kummer
end FormalDerivativeRiemann
