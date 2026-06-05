import FormalDerivativeSchanuel.Positive.KubotaTwist

/-!
# Kubota 扭转与函数求值的交换

`twist` 同时对系数施加 `σ` 并作仿射变量替换。若把变量 `X_i` 解释为实际
函数 `L_i`，且 `σ(L_i)=A_iL_i+B_i`，则 `aeval L (twist σ A B P)` 等于
`eval₂ σ (σ∘L) P`。这是把实际函数关系接入 Kubota 下降层的边界引理。
-/

namespace FormalDerivativeSchanuel
namespace Kubota

open MvPolynomial

variable {U ι : Type*} [Field U]

/-- **求值与扭转交换**：实际函数的仿射方程把两种解释对齐。 -/
theorem aeval_twist_eq_eval₂
    (σ : U ≃+* U) (A B : ι → U) (L : ι → U)
    (hL : ∀ i, σ (L i) = A i * L i + B i)
    (P : MvPolynomial ι U) :
    aeval L (twist σ A B P) = eval₂ σ.toRingHom (σ ∘ L) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [twist]
  | add P Q hP hQ =>
      rw [twist_add, map_add, eval₂_add]
      change aeval L (twist σ A B P) + aeval L (twist σ A B Q)
        = eval₂ σ.toRingHom (σ ∘ L) P + eval₂ σ.toRingHom (σ ∘ L) Q
      rw [hP, hQ]
  | mul_X P i hP =>
      rw [twist_mul, twist_X]
      rw [map_mul, eval₂_mul, eval₂_X]
      change aeval L (twist σ A B P) * aeval L (C (A i) * X i + C (B i))
        = eval₂ σ.toRingHom (σ ∘ L) P * (σ (L i))
      rw [hP]
      have heval : aeval L (C (A i) * X i + C (B i)) = A i * L i + B i := by
        simp
      rw [heval, hL i]

/-- 若 `eval₂ σ (σ∘L) P = 0`，则扭转后的多项式在原函数组上求值为零。 -/
theorem aeval_twist_eq_zero_of_eval₂_eq_zero
    (σ : U ≃+* U) (A B : ι → U) (L : ι → U)
    (hL : ∀ i, σ (L i) = A i * L i + B i)
    {P : MvPolynomial ι U} (hP : eval₂ σ.toRingHom (σ ∘ L) P = 0) :
    aeval L (twist σ A B P) = 0 := by
  rw [aeval_twist_eq_eval₂ σ A B L hL P, hP]

end Kubota
end FormalDerivativeSchanuel
