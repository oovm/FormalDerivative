import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Kubota–Pellarin 扭转引理（第一层：次数比较与逆扭转）

Pellarin（2007）短证明中「函数层代数关系 ⇒ 线性关系」的代数核心是一个 Kubota 型引理：
设 `U` 是特征 `p` 的域，`σ` 是 `U` 的自同构，对 `A_i ∈ U^×`、`B_i ∈ U` 定义扭转

`P ↦ P^σ(A_1X_1+B_1, …, A_NX_N+B_N)`。

若非零多项式 `P` 满足 `twist P = Q·P`，则 `Q` 必为常数；进一步迭代偏导数与 `p` 次根可得
线性多项式。本文件交付第一层：**扭转保持总次数**（及逆扭转恒等），从而得到
`twist P = Q·P ⇒ Q ∈ U` 的次数比较引理。

后续层（偏导数闭合、`p` 次根下降、线性多项式结论）在独立块中推进。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Kubota

variable {U : Type*} [Field U]
variable {ι : Type*}

open MvPolynomial

/-- Frobenius-半线性扭转：`P ↦ P^σ(A_i X_i + B_i)`。 -/
noncomputable def twist (σ : U ≃+* U) (A B : ι → U)
    (P : MvPolynomial ι U) : MvPolynomial ι U :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (A i) * MvPolynomial.X i
    + MvPolynomial.C (B i)) (MvPolynomial.map σ.toRingHom P)

@[simp]
theorem twist_zero (σ : U ≃+* U) (A B : ι → U) : twist σ A B 0 = 0 := by
  simp [twist]

@[simp]
theorem twist_add (σ : U ≃+* U) (A B : ι → U) (P Q : MvPolynomial ι U) :
    twist σ A B (P + Q) = twist σ A B P + twist σ A B Q := by
  simp [twist]

@[simp]
theorem twist_mul (σ : U ≃+* U) (A B : ι → U) (P Q : MvPolynomial ι U) :
    twist σ A B (P * Q) = twist σ A B P * twist σ A B Q := by
  simp [twist]

@[simp]
theorem twist_one (σ : U ≃+* U) (A B : ι → U) : twist σ A B 1 = 1 := by
  simp [twist]

/-- 常数项的扭转：系数作用 `σ`。 -/
@[simp]
theorem twist_C (σ : U ≃+* U) (A B : ι → U) (a : U) :
    twist σ A B (MvPolynomial.C a) = MvPolynomial.C (σ a) := by
  simp [twist]

/-- 生成元的扭转：`X_i ↦ A_iX_i + B_i`。 -/
@[simp]
theorem twist_X (σ : U ≃+* U) (A B : ι → U) (i : ι) :
    twist σ A B (MvPolynomial.X i)
      = MvPolynomial.C (A i) * MvPolynomial.X i + MvPolynomial.C (B i) := by
  simp [twist]

/-- 扭转对幂。 -/
theorem twist_pow (σ : U ≃+* U) (A B : ι → U) (P : MvPolynomial ι U) (n : ℕ) :
    twist σ A B (P ^ n) = twist σ A B P ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, twist_mul, ih]

/-- 扭转对有限和。 -/
theorem twist_finset_sum (σ : U ≃+* U) (A B : ι → U) {κ : Type*}
    (s : Finset κ) (f : κ → MvPolynomial ι U) :
    twist σ A B (∑ i ∈ s, f i) = ∑ i ∈ s, twist σ A B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, twist_add, ih]

/-- 扭转对有限积。 -/
theorem twist_finset_prod (σ : U ≃+* U) (A B : ι → U) {κ : Type*}
    (s : Finset κ) (f : κ → MvPolynomial ι U) :
    twist σ A B (∏ i ∈ s, f i) = ∏ i ∈ s, twist σ A B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, twist_mul, ih]

/-! ## 次数估计 -/

/-- 线性因子的总次数 ≤ 1（`A_i ≠ 0`）。 -/
theorem totalDegree_lin (A B : ι → U) (hA : ∀ i, A i ≠ 0) (i : ι) :
    (MvPolynomial.C (A i) * MvPolynomial.X i + MvPolynomial.C (B i)).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_mul_of_isDomain ?_ ?_]
    · rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
    · exact MvPolynomial.C_ne_zero.mpr (hA i)
    · exact MvPolynomial.X_ne_zero _
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1

/-- 有限积的总次数 ≤ 各因子总次数之和。 -/
theorem totalDegree_finset_prod_le {κ : Type*} (s : Finset κ)
    (f : κ → MvPolynomial ι U) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (MvPolynomial.totalDegree_mul _ _).trans (add_le_add le_rfl ih)

/-- **单项式的扭转次数**：`deg (twist (monomial s c)) ≤ |s|`。 -/
theorem totalDegree_twist_monomial (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    (s : ι →₀ ℕ) (c : U) :
    (twist σ A B (MvPolynomial.monomial s c)).totalDegree ≤ s.sum fun _ e => e := by
  classical
  rw [MvPolynomial.monomial_eq, twist_mul, twist_C]
  -- 乘积部分的扭转
  have hprod : twist σ A B (s.prod fun n e => MvPolynomial.X n ^ e)
      = s.prod fun n e => (twist σ A B (MvPolynomial.X n)) ^ e := by
    rw [Finsupp.prod, Finsupp.prod, twist_finset_prod]
    exact Finset.prod_congr rfl fun i _ => twist_pow σ A B _ _
  rw [hprod]
  -- 次数：常数项 + 各线性因子幂
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_finset_prod_le s.support
    (fun i => (twist σ A B (MvPolynomial.X i)) ^ (s i))).trans ?_
  have hterm : ∀ i ∈ s.support,
      ((twist σ A B (MvPolynomial.X i)) ^ (s i)).totalDegree ≤ s i := by
    intro i _
    rw [twist_X]
    have hlin := totalDegree_lin A B hA i
    calc ((MvPolynomial.C (A i) * MvPolynomial.X i
            + MvPolynomial.C (B i)) ^ (s i)).totalDegree
        ≤ s i * (MvPolynomial.C (A i) * MvPolynomial.X i
            + MvPolynomial.C (B i)).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ s i * 1 := Nat.mul_le_mul_left _ hlin
      _ = s i := mul_one _
  calc ∑ i ∈ s.support,
        ((twist σ A B (MvPolynomial.X i)) ^ (s i)).totalDegree
      ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum hterm
    _ = s.sum (fun _ e => e) := rfl

/-- **扭转不升总次数**：`deg (twist P) ≤ deg P`。 -/
theorem totalDegree_twist_le (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    (P : MvPolynomial ι U) :
    (twist σ A B P).totalDegree ≤ P.totalDegree := by
  classical
  -- 按单项式分解
  have hsum_le : ∀ (t : Finset (ι →₀ ℕ)),
      (∑ s ∈ t, twist σ A B (MvPolynomial.monomial s (P.coeff s))).totalDegree
        ≤ t.sup (fun s => s.sum fun _ e => e) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · exact (totalDegree_twist_monomial σ A B hA a (P.coeff a)).trans
            (Finset.le_sup (f := fun s => s.sum fun _ e => e)
              (Finset.mem_insert_self a t))
        · exact ih.trans (Finset.sup_le fun b hb =>
            Finset.le_sup (f := fun s => s.sum fun _ e => e)
              (Finset.mem_insert_of_mem hb))
  calc (twist σ A B P).totalDegree
      = (twist σ A B (∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s))).totalDegree :=
        congrArg (fun X => (twist σ A B X).totalDegree) (MvPolynomial.as_sum P)
    _ = (∑ s ∈ P.support, twist σ A B (MvPolynomial.monomial s (P.coeff s))).totalDegree := by
        rw [twist_finset_sum]
    _ ≤ P.totalDegree := hsum_le P.support

/-! ## 逆扭转与次数比较 -/

/-- 逆扭转的线性系数：`A'_i = (σ⁻¹ A_i)⁻¹`。 -/
noncomputable def invA (σ : U ≃+* U) (A : ι → U) : ι → U :=
  fun i => (σ.symm (A i))⁻¹

/-- 逆扭转的常数项：`B'_i = −(σ⁻¹ A_i)⁻¹·σ⁻¹ B_i`。 -/
noncomputable def invB (σ : U ≃+* U) (A B : ι → U) : ι → U :=
  fun i => -((σ.symm (A i))⁻¹ * σ.symm (B i))

/-- 逆扭转在生成元上回到 `X_i`。 -/
theorem twist_lin_inv (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0) (i : ι) :
    twist σ.symm (invA σ A) (invB σ A B)
      (MvPolynomial.C (A i) * MvPolynomial.X i + MvPolynomial.C (B i))
      = MvPolynomial.X i := by
  rw [twist_add, twist_mul, twist_C, twist_X, twist_C]
  simp only [invA, invB]
  set β : U := σ.symm (A i) with hβ
  have hβ0 : β ≠ 0 := by
    rw [hβ]
    exact fun h => hA i (σ.symm.injective (by simpa using h))
  change MvPolynomial.C β * (MvPolynomial.C β⁻¹ * MvPolynomial.X i
      + MvPolynomial.C (-(β⁻¹ * σ.symm (B i)))) + MvPolynomial.C (σ.symm (B i))
    = MvPolynomial.X i
  have h1 : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ0
  have h2 : β * (-(β⁻¹ * σ.symm (B i))) + σ.symm (B i) = 0 := by
    rw [mul_neg, ← mul_assoc, h1, one_mul]
    exact neg_add_cancel _
  calc MvPolynomial.C β * (MvPolynomial.C β⁻¹ * MvPolynomial.X i
        + MvPolynomial.C (-(β⁻¹ * σ.symm (B i)))) + MvPolynomial.C (σ.symm (B i))
      = (MvPolynomial.C β * MvPolynomial.C β⁻¹ * MvPolynomial.X i)
        + (MvPolynomial.C β * MvPolynomial.C (-(β⁻¹ * σ.symm (B i)))
          + MvPolynomial.C (σ.symm (B i))) := by ring
    _ = MvPolynomial.C (β * β⁻¹) * MvPolynomial.X i
        + MvPolynomial.C (β * (-(β⁻¹ * σ.symm (B i))) + σ.symm (B i)) := by
        rw [← MvPolynomial.C_mul, ← MvPolynomial.C_mul, ← MvPolynomial.C_add]
    _ = MvPolynomial.X i := by
        rw [h1, h2, MvPolynomial.C_1, MvPolynomial.C_0, one_mul, add_zero]

/-- **逆扭转恒等**：`twist σ⁻¹ (invA) (invB) (twist σ A B P) = P`。 -/
theorem twist_inv_twist (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    (P : MvPolynomial ι U) :
    twist σ.symm (invA σ A) (invB σ A B) (twist σ A B P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
      rw [twist_mul, twist_X, twist_mul, twist_lin_inv σ A B hA i, hp]

/-- **扭转保持总次数**：`deg (twist P) = deg P`。 -/
theorem totalDegree_twist (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    (P : MvPolynomial ι U) :
    (twist σ A B P).totalDegree = P.totalDegree := by
  refine le_antisymm (totalDegree_twist_le σ A B hA P) ?_
  have hA' : ∀ i, invA σ A i ≠ 0 := by
    intro i
    rw [invA]
    exact inv_ne_zero (fun h => hA i (σ.symm.injective (by simpa using h)))
  have hinv := totalDegree_twist_le σ.symm (invA σ A) (invB σ A B) hA'
    (twist σ A B P)
  rw [twist_inv_twist σ A B hA P] at hinv
  exact hinv

/-- **次数比较引理**：若 `P ≠ 0` 且 `twist P = Q·P`，则 `Q` 是常数。 -/
theorem exists_eq_C_of_twist_eq_mul (σ : U ≃+* U) (A B : ι → U)
    (hA : ∀ i, A i ≠ 0) {P Q : MvPolynomial ι U} (hP : P ≠ 0)
    (h : twist σ A B P = Q * P) :
    ∃ c : U, Q = MvPolynomial.C c := by
  have htw : twist σ A B P ≠ 0 := by
    intro h0
    apply hP
    have := twist_inv_twist σ A B hA P
    rw [h0, twist_zero] at this
    exact this.symm
  have hQ : Q ≠ 0 := by
    rintro rfl
    rw [zero_mul] at h
    exact htw h
  have hdeg : Q.totalDegree = 0 := by
    have hmul : (Q * P).totalDegree = Q.totalDegree + P.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hQ hP
    have htwdeg : (twist σ A B P).totalDegree = P.totalDegree :=
      totalDegree_twist σ A B hA P
    rw [h] at htwdeg
    omega
  exact ⟨Q.coeff 0, (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp hdeg⟩

/-! ## 偏导数闭合

扭转把 `∂_i` 变成 `A_i·∂_i`：`∂_i (P^σ(AX+B)) = A_i·(∂_iP)^σ(AX+B)`。
这是下降层的关键：若 `P` 是扭转特征向量 `twist P = c·P`，则每个 `∂_iP` 也是
特征向量，特征值为 `c/A_i`。 -/

/-- **偏导数与扭转的链式法则**：`∂_i (twist P) = A_i · twist (∂_i P)`。 -/
theorem pderiv_twist (σ : U ≃+* U) (A B : ι → U) (P : MvPolynomial ι U) (i : ι) :
    MvPolynomial.pderiv i (twist σ A B P)
      = MvPolynomial.C (A i) * twist σ A B (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [twist_C, MvPolynomial.pderiv_C, MvPolynomial.pderiv_C, twist_zero, mul_zero]
  | add p q hp hq =>
      rw [twist_add, map_add, hp, hq, map_add, twist_add, mul_add]
  | mul_X p j hp =>
      rw [twist_mul, twist_X, MvPolynomial.pderiv_mul, hp, map_add,
        MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_C, add_zero,
        MvPolynomial.pderiv_X]
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, twist_add, twist_mul, twist_X,
        twist_mul]
      by_cases h : i = j
      · subst h
        simp only [Pi.single_eq_same, twist_one, mul_one]
        ring
      · have h' : j ≠ i := fun hji => h hji.symm
        simp [Pi.single_eq_of_ne h']
        ring

/-! ## 特征向量的传播

记 `IsEigenWith σ A B c P` 为 `twist P = c·P`。乘性、幂、偏导数都保持该性质，
其中偏导数把特征值 `c` 变成 `c/A_i`。这是 Pellarin 下降算法「从任意特征多项式
生成线性特征多项式」的第一步。 -/

/-- 扭转的特征向量（特征值 `c`）。 -/
def IsEigenWith (σ : U ≃+* U) (A B : ι → U) (c : U) (P : MvPolynomial ι U) : Prop :=
  twist σ A B P = MvPolynomial.C c * P

/-- 同特征值的特征向量之和。 -/
theorem isEigenWith_add {σ : U ≃+* U} {A B : ι → U} {c : U} {P Q : MvPolynomial ι U}
    (hP : IsEigenWith σ A B c P) (hQ : IsEigenWith σ A B c Q) :
    IsEigenWith σ A B c (P + Q) := by
  unfold IsEigenWith at *
  rw [twist_add, hP, hQ, mul_add]

/-- 特征向量之积，特征值相乘。 -/
theorem isEigenWith_mul {σ : U ≃+* U} {A B : ι → U} {c d : U} {P Q : MvPolynomial ι U}
    (hP : IsEigenWith σ A B c P) (hQ : IsEigenWith σ A B d Q) :
    IsEigenWith σ A B (c * d) (P * Q) := by
  unfold IsEigenWith at *
  rw [twist_mul, hP, hQ]
  calc MvPolynomial.C c * P * (MvPolynomial.C d * Q)
      = (MvPolynomial.C c * MvPolynomial.C d) * (P * Q) := by ring
    _ = MvPolynomial.C (c * d) * (P * Q) := by rw [MvPolynomial.C_mul]

/-- 特征向量的幂，特征值取幂。 -/
theorem isEigenWith_pow {σ : U ≃+* U} {A B : ι → U} {c : U} {P : MvPolynomial ι U}
    (h : IsEigenWith σ A B c P) (n : ℕ) : IsEigenWith σ A B (c ^ n) (P ^ n) := by
  unfold IsEigenWith at *
  rw [twist_pow, h, mul_pow, MvPolynomial.C_pow]

/-- **偏导数传播**：特征向量的偏导数仍是特征向量，特征值除以 `A_i`。 -/
theorem isEigenWith_pderiv {σ : U ≃+* U} {A B : ι → U} {c : U} {P : MvPolynomial ι U}
    (h : IsEigenWith σ A B c P) (i : ι) (hA : A i ≠ 0) :
    IsEigenWith σ A B (c / A i) (MvPolynomial.pderiv i P) := by
  unfold IsEigenWith at *
  have h1 := pderiv_twist σ A B P i
  rw [h, MvPolynomial.pderiv_C_mul] at h1
  calc twist σ A B (MvPolynomial.pderiv i P)
      = MvPolynomial.C ((A i)⁻¹) *
          (MvPolynomial.C (A i) * twist σ A B (MvPolynomial.pderiv i P)) := by
        rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ hA, MvPolynomial.C_1,
          one_mul]
    _ = MvPolynomial.C ((A i)⁻¹) * (MvPolynomial.C c * MvPolynomial.pderiv i P) := by
        rw [h1]
    _ = MvPolynomial.C (c / A i) * MvPolynomial.pderiv i P := by
        rw [← mul_assoc, ← MvPolynomial.C_mul]
        congr 1
        rw [div_eq_inv_mul, mul_comm]

end Kubota
end FormalDerivativeSchanuel
