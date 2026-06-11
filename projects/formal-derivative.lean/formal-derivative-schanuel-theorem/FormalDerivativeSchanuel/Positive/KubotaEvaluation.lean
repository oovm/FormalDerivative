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

/-! ## 点值多项式关系的单项式向量形式 -/

/-- 单项式 `X^m` 在实际函数向量 `L` 处的值。 -/
noncomputable def monomialValue (L : ι → U) (m : ι →₀ ℕ) : U :=
  m.prod fun i e => L i ^ e

theorem monomialValue_eq_eval₂_monomial (L : ι → U) (m : ι →₀ ℕ) :
    monomialValue L m = eval₂ (RingHom.id U) L (MvPolynomial.monomial m (1 : U)) := by
  rw [MvPolynomial.eval₂_monomial, RingHom.id_apply, one_mul]
  rfl

/-- 任意多项式的普通系数求值等于支集上的“系数 × 单项式值”之和。 -/
theorem eval₂_id_eq_sum_support (L : ι → U) (P : MvPolynomial ι U) :
    eval₂ (RingHom.id U) L P = ∑ m ∈ P.support, P.coeff m * monomialValue L m := by
  conv_lhs => rw [P.as_sum]
  rw [eval₂_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.eval₂_monomial, RingHom.id_apply, monomialValue]

/-- 标准 `U`-代数上的 `aeval` 与普通系数求值一致。 -/
theorem aeval_eq_eval₂_id (L : ι → U) (P : MvPolynomial ι U) :
    aeval L P = eval₂ (RingHom.id U) L P := by
  rw [MvPolynomial.aeval_def]
  congr 1

/-- **点值关系的有限线性形式**：以 `P.support` 为指标，系数为 `P.coeff m`，
辅助向量为 `monomialValue L m`。非零 `P` 保证至少一个系数非零。

这只是 ABP 提升的输入形状；它不声称原点值多项式本身可提升为零函数，
也不声称任意 `P` 已满足 Kubota 特征方程。 -/
theorem exists_monomial_linear_relation (L : ι → U)
    (P : MvPolynomial ι U) (hP : P ≠ 0)
    (heval : eval₂ (RingHom.id U) L P = 0) :
    ∃ (c : ↥P.support → U) (v : ↥P.support → U) (j : ↥P.support),
      c j ≠ 0 ∧ ∑ m ∈ Finset.univ, c m * v m = 0 := by
  have hsupport : P.support.Nonempty := by
    by_contra h
    apply hP
    have hempty : P.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    exact MvPolynomial.support_eq_empty.mp hempty
  obtain ⟨m, hm⟩ := hsupport
  let j : ↥P.support := ⟨m, hm⟩
  refine ⟨fun m => P.coeff m.1, fun m => monomialValue L m.1, j, ?_, ?_⟩
  · exact MvPolynomial.mem_support_iff.mp hm
  · have hsum := eval₂_id_eq_sum_support L P
    rw [heval] at hsum
    change ∑ m : ↥P.support, P.coeff (m : ι →₀ ℕ) * monomialValue L (m : ι →₀ ℕ) = 0
    convert hsum.symm using 1
    exact (Finset.sum_subtype P.support (fun _ => Iff.rfl)
      (fun m => P.coeff m * monomialValue L m)).symm

/-- 与点值单项式向量对应的形式单项式。 -/
noncomputable def monomialPolynomial (m : ι →₀ ℕ) : MvPolynomial ι U :=
  MvPolynomial.monomial m 1

@[simp]
theorem eval₂_id_monomialPolynomial (L : ι → U) (m : ι →₀ ℕ) :
    eval₂ (RingHom.id U) L (monomialPolynomial m) = monomialValue L m := by
  exact monomialValue_eq_eval₂_monomial L m |>.symm

/-- **形式分解恒等式**：`P` 等于其支集上的常数系数乘形式单项式之和。 -/
theorem sum_support_C_mul_monomialPolynomial (P : MvPolynomial ι U) :
    (∑ m : ↥P.support, C (P.coeff (m : ι →₀ ℕ)) * monomialPolynomial (m : ι →₀ ℕ))
      = P := by
  rw [← Finset.sum_subtype P.support (fun _ => Iff.rfl)
    (fun m => C (P.coeff m) * monomialPolynomial m)]
  conv_rhs => rw [P.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp [monomialPolynomial, MvPolynomial.C_mul_monomial]

/-- 若原多项式在 `L` 处为零，则其形式单项式支集的线性组合也在 `L` 处为零。 -/
theorem eval₂_id_sum_support_eq_zero (L : ι → U) (P : MvPolynomial ι U)
    (heval : eval₂ (RingHom.id U) L P = 0) :
    eval₂ (RingHom.id U) L
      (∑ m : ↥P.support, C (P.coeff (m : ι →₀ ℕ)) * monomialPolynomial (m : ι →₀ ℕ)) = 0 := by
  rw [sum_support_C_mul_monomialPolynomial, heval]

/-- ABP 提升所需的形式有限族：每个辅助变量对应一个单项式，
且其在原函数向量处的点值满足同一线性关系。 -/
theorem exists_formal_monomial_family (L : ι → U)
    (P : MvPolynomial ι U) (hP : P ≠ 0) :
    ∃ (c : ↥P.support → U) (Q : ↥P.support → MvPolynomial ι U) (j : ↥P.support),
      c j ≠ 0 ∧ (∀ m, Q m = monomialPolynomial m.1) ∧
      eval₂ (RingHom.id U) L (∑ m : ↥P.support, C (c m) * Q m) =
        eval₂ (RingHom.id U) L P := by
  have hsupport : P.support.Nonempty := by
    by_contra h
    apply hP
    exact MvPolynomial.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
  obtain ⟨m, hm⟩ := hsupport
  let j : ↥P.support := ⟨m, hm⟩
  let c : ↥P.support → U := fun m => P.coeff m.1
  have hj : c j ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  refine ⟨c, fun m => monomialPolynomial m.1, j, hj, fun _ => rfl, ?_⟩
  rw [eval₂_sum]
  simp only [eval₂_mul, eval₂_C, RingHom.id_apply, eval₂_id_monomialPolynomial]
  change ∑ x : ↥P.support, P.coeff (x : ι →₀ ℕ) * monomialValue L (x : ι →₀ ℕ)
    = eval₂ (RingHom.id U) L P
  rw [← Finset.sum_subtype P.support (fun _ => Iff.rfl)
    (fun m => P.coeff m * monomialValue L m)]
  exact (eval₂_id_eq_sum_support L P).symm

end Kubota
end FormalDerivativeSchanuel
