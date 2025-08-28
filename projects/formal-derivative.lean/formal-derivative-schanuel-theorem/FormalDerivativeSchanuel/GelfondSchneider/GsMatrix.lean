import FormalDerivativeSchanuel.GelfondSchneider.GsSetup
import Mathlib.RingTheory.Algebraic.Denominator
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Gelfond–Schneider：数域矩阵与实行列式的对应

第四个逻辑块（a）：反设 `γ = a^b` 代数后，取数域 `E = ℚ(a, b, γ)`。
GS 矩阵元 `(m+nb)^j a^{ms} γ^{ns}` 是 `E` 中元素，而实取值矩阵
`confluentMat (λ) (t) R e` 恰是它在嵌入 `ι : E →ₐ[ℚ] ℂ` 下的像。

于是实行列式 `gsDelta` 的复化等于 `ι` 作用在 `E` 上行列式上：
每一步形式导数产生的权重 `(m+nb)^j` 都留在同一个数域内，
这是反设 `b, γ` 代数后才有的补偿条件。
-/

namespace FormalDerivativeSchanuel
namespace GelfondSchneider

open Matrix SixExponentials

/-- GS 数域矩阵元：`(m + n·b)^j · a^(m(s+1)) · γ^(n(s+1))`。 -/
noncomputable def gsEntryE {E : Type*} [Field E] [Algebra ℚ E]
    (a b γ : E) (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D)
    (i j : Fin (K * R)) : E :=
  let mn := e i
  let sj := finProdEquiv K R j
  ((mn.1 : E) + (mn.2 : E) * b) ^ sj.2.val *
    a ^ (mn.1.val * (sj.1.val + 1)) * γ ^ (mn.2.val * (sj.1.val + 1))

/-- GS 数域矩阵。 -/
noncomputable def gsMatE {E : Type*} [Field E] [Algebra ℚ E]
    (a b γ : E) (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    Matrix (Fin (K * R)) (Fin (K * R)) E :=
  Matrix.of (fun i j => gsEntryE a b γ D K R e i j)

/-- 数域矩阵在嵌入下的像等于实取值矩阵的复化。 -/
theorem map_gsMatE {E : Type*} [Field E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) {a b γ : E} {ar br γr : ℝ}
    (ha : ι a = (ar : ℂ)) (hb : ι b = (br : ℂ)) (hγ : ι γ = (γr : ℂ))
    (har : 0 < ar) (hγr : γr = Real.exp (br * Real.log ar))
    (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    (gsMatE a b γ D K R e).map (ι : E →+* ℂ) =
      (confluentMat (fun i => (gsFreq br D (e i) : ℝ)) (gsNode ar K) R
        (finProdEquiv K R)).map (algebraMap ℝ ℂ) := by
  classical
  ext i j
  have hexp :
      (Real.exp (gsFreq br D (e i) * gsNode ar K ((finProdEquiv K R j).1)) : ℂ)
      = (ar : ℂ) ^ ((e i).1.val * ((finProdEquiv K R j).1.val + 1)) *
        (γr : ℂ) ^ ((e i).2.val * ((finProdEquiv K R j).1.val + 1)) := by
    rw [gsEntry_exp har hγr]
    push_cast
    ring
  simp only [gsMatE, Matrix.of_apply, map_apply, gsEntryE, confluentMat_apply,
    map_mul, map_pow, map_add, map_natCast]
  rw [show (ι : E →+* ℂ) a = (ar : ℂ) from ha,
    show (ι : E →+* ℂ) b = (br : ℂ) from hb,
    show (ι : E →+* ℂ) γ = (γr : ℂ) from hγ]
  rw [show (algebraMap ℝ ℂ)
      (Real.exp (gsFreq br D (e i) * gsNode ar K ((finProdEquiv K R j).1))) = _ from hexp]
  simp only [gsFreq]
  push_cast
  ring_nf
  rfl

/-- 实行列式的复化 = 嵌入作用在数域行列式上。 -/
theorem gsDelta_eq_map_det {E : Type*} [Field E] [Algebra ℚ E]
    (ι : E →ₐ[ℚ] ℂ) {a b γ : E} {ar br γr : ℝ}
    (ha : ι a = (ar : ℂ)) (hb : ι b = (br : ℂ)) (hγ : ι γ = (γr : ℂ))
    (har : 0 < ar) (hγr : γr = Real.exp (br * Real.log ar))
    (D K R : ℕ) (e : Fin (K * R) ≃ Fin D × Fin D) :
    ((gsDelta ar br D K R e : ℝ) : ℂ) =
      ι ((gsMatE a b γ D K R e).det) := by
  classical
  have hmap := RingHom.map_det (algebraMap ℝ ℂ)
    (confluentMat (fun i => (gsFreq br D (e i) : ℝ)) (gsNode ar K) R
      (finProdEquiv K R))
  have h2 := RingHom.map_det (ι : E →+* ℂ) (gsMatE a b γ D K R e)
  calc ((gsDelta ar br D K R e : ℝ) : ℂ)
      = ((confluentMat (fun i => (gsFreq br D (e i) : ℝ)) (gsNode ar K) R
          (finProdEquiv K R)).map (algebraMap ℝ ℂ)).det := hmap
    _ = ((gsMatE a b γ D K R e).map (ι : E →+* ℂ)).det := by
        rw [map_gsMatE ι ha hb hγ har hγr D K R e]
    _ = ι ((gsMatE a b γ D K R e).det) := h2.symm

end GelfondSchneider
end FormalDerivativeSchanuel
