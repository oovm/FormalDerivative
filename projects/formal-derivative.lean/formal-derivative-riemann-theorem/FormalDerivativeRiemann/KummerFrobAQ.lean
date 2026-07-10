import FormalDerivativeRiemann.KummerFrobFinset
import FormalDerivativeRiemann.KummerCubicFrobChar
import FormalDerivativeRiemann.KummerEuler
import FormalDerivativeRiemann.KummerGenLSeries

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Frobenius 协变与 AQ 不变性（逻辑块 S54）

若 `σ : K ≃+* K` 在元素上为 `σ(x)=x^t`，且 `D.mapσ=D`，则

`Res(P.mapσ, D) = σ(Res(P,D))) = Res(P,D)^t`，

故

`kummerRes ψ D (P.mapσ) = kummerRes (ψ^t) D P`。

结合 S53 中 `P↦P.mapσ` 对首一 `n` 次集合的置换，得到

`AQ_ψ(n) = AQ_{ψ^t}(n)`。

特别地，`K=F_{q²}`、`σ(x)=x^q`、`D` 来自底域且 `q≡2 mod3` 时，
S52 给 `ψ^q=ψ²`，所以 `AQ_ψ=AQ_{ψ²}`，进而两个 L 多项式相同。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- 零延拓特征与幂交换（`t ≠ 0`）。 -/
theorem kummerChar_pow_apply (ψ : MulChar Kˣ ℂ) {t : ℕ} (ht : t ≠ 0) (a : K) :
    kummerChar (ψ ^ t) a = (kummerChar ψ a) ^ t := by
  by_cases ha : a = 0
  · subst a
    rw [kummerChar_zero, kummerChar_zero, zero_pow ht]
  · let u : Kˣ := Units.mk0 a ha
    have hu : (u : K) = a := rfl
    rw [← hu, kummerChar_apply_unit, kummerChar_apply_unit,
      MulChar.pow_apply' ψ ht u]

/-- **结式–特征协变**：`σ(x)=x^t`、`σD=D` 时
`kummerRes ψ D (P.mapσ) = kummerRes (ψ^t) D P`。 -/
theorem kummerRes_map_ringEquiv_pow (σ : K ≃+* K) (t : ℕ) (ht : t ≠ 0)
    (hσpow : ∀ x : K, σ x = x ^ t) {D : K[X]} (hD : D.map σ.toRingHom = D)
    (ψ : MulChar Kˣ ℂ) (P : K[X]) :
    kummerRes ψ D (P.map σ.toRingHom) = kummerRes (ψ ^ t) D P := by
  unfold kummerRes
  have hres0 := resultant_map_map (φ := σ.toRingHom) (f := P) (g := D)
    (m := P.natDegree) (n := D.natDegree)
  have hdegP : (P.map σ.toRingHom).natDegree = P.natDegree := by
    rw [natDegree_map]
  have hres : (P.map σ.toRingHom).resultant D = σ (P.resultant D) := by
    have h := hres0
    rw [hD] at h
    change (P.map σ.toRingHom).resultant D (P.map σ.toRingHom).natDegree D.natDegree
      = σ (P.resultant D P.natDegree D.natDegree)
    rw [hdegP]
    exact h
  rw [hres, hσpow, map_pow]
  exact (kummerChar_pow_apply ψ ht (P.resultant D)).symm

/-- **AQ 的 Frobenius 不变性**：`AQ_ψ(n) = AQ_{ψ^t}(n)`。 -/
theorem AQ_eq_of_map_ringEquiv_pow (σ : K ≃+* K) (t : ℕ) (ht : t ≠ 0)
    (hσpow : ∀ x : K, σ x = x ^ t) {D : K[X]} (hD : D.map σ.toRingHom = D)
    (ψ : MulChar Kˣ ℂ) (n : ℕ) :
    AQ (kummerRes ψ D) n = AQ (kummerRes (ψ ^ t) D) n := by
  classical
  let S := monicFinsetQ (k := K) n
  let f : K[X] → K[X] := fun P => P.map σ.toRingHom
  have hinj : Set.InjOn f ↑S := fun P _ Q _ h => map_ringEquiv_injective σ h
  have himg : Finset.image f S = S := image_map_monicFinsetQ σ n
  have hsum := Finset.sum_image (g := f) (s := S)
    (f := fun Q => kummerRes ψ D Q) hinj
  rw [himg] at hsum
  unfold AQ
  change ∑ P ∈ S, kummerRes ψ D P = ∑ P ∈ S, kummerRes (ψ ^ t) D P
  rw [hsum]
  exact Finset.sum_congr rfl (fun P _ => kummerRes_map_ringEquiv_pow σ t ht hσpow hD ψ P)

/-- **L 多项式相同**：`AQ_ψ=AQ_{ψ^t}` ⇒ `Lψ=L_{ψ^t}`。 -/
theorem LpolyGenR_eq_of_AQ_pow (σ : K ≃+* K) (t : ℕ) (ht : t ≠ 0)
    (hσpow : ∀ x : K, σ x = x ^ t) {D : K[X]} (hD : D.map σ.toRingHom = D)
    {m : ℕ} {φ φ' : Xm K m} (hφ : φ'.1 = φ.1 ^ t) (r : ℕ) :
    LpolyGenR φ D r = LpolyGenR φ' D r := by
  apply Polynomial.ext
  intro n
  rw [coeff_LpolyGenR, coeff_LpolyGenR]
  by_cases hn : n < r
  · simp only [hn, if_true]
    rw [hφ]
    exact AQ_eq_of_map_ringEquiv_pow σ t ht hσpow hD φ.1 n
  · simp only [hn, if_false]

end Kummer
end FormalDerivativeRiemann
