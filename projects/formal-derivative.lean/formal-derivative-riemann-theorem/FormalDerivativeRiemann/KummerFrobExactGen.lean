import FormalDerivativeRiemann.KummerFrobMGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 单列 Kummer 函数的 Frobenius 精确范数次数（逻辑块 S68）

对 `u=A(X)y^j`，S63 已给出

`deg Norm(u)=j·d+m·deg A`。

当 `e=mq+1` 时，`frobM` 把它变为 `D^q A^e y^j`，且 `je=j+mq`。
因此

`deg Norm(frobM u)=j·d+m(q·d+e·deg A)=e·(j·d+m·deg A)`。

这里没有求和抵消，所以是精确等式而非上界。多列之和的最高次非抵消
仍需独立论证，不能由本块自动推出。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- 只有第 `j` 列非零的分量函数。 -/
noncomputable def cfuncMSingle {m : ℕ} {D : F[X]} (j : Fin m) (A : F[X]) :
    CFuncM m D where
  A k := if k = j then A else 0

@[simp] theorem cfuncMSingle_A_self {m : ℕ} {D : F[X]} (j : Fin m) (A : F[X]) :
    (cfuncMSingle (D := D) j A).A j = A := by
  simp [cfuncMSingle]

theorem cfuncMSingle_A_ne {m : ℕ} {D : F[X]} (j k : Fin m) (A : F[X])
    (h : k ≠ j) : (cfuncMSingle (D := D) j A).A k = 0 := by
  simp [cfuncMSingle, h]

/-- 单列函数的 `Y`-多项式就是 `C(A)Y^j`。 -/
theorem cfuncMPoly_cfuncMSingle {m : ℕ} {D : F[X]} (j : Fin m) (A : F[X]) :
    cfuncMPoly (cfuncMSingle (D := D) j A)
      = Polynomial.C A * Polynomial.X ^ (j.val) := by
  classical
  unfold cfuncMPoly
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [cfuncMSingle_A_ne j k A hkj, Polynomial.C_0, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- 非零 `A` 给出非零单列函数。 -/
theorem cfuncMSingle_ne_zero {m : ℕ} {D : F[X]} {j : Fin m} {A : F[X]}
    (hA : A ≠ 0) : cfuncMSingle (D := D) j A ≠ 0 := by
  intro h
  have hj := congrArg (fun u : CFuncM m D => u.A j) h
  simp only [cfuncMSingle_A_self, CFuncM.zero_A] at hj
  exact hA hj

/-- `e>0` 时，Frobenius 扭幂保持单列形式。 -/
theorem frobM_cfuncMSingle {m e : ℕ} (he : 0 < e) {D : F[X]}
    (j : Fin m) (A : F[X]) :
    frobM D e (cfuncMSingle (D := D) j A)
      = cfuncMSingle (D := D) j (D ^ kummerFrobDPow m e j.val * A ^ e) := by
  classical
  apply CFuncM.ext
  intro k
  by_cases hkj : k = j
  · subst k
    simp [frobM]
  · have h0 : (cfuncMSingle (D := D) j A).A k = 0 :=
      cfuncMSingle_A_ne j k A hkj
    simp [frobM, h0, zero_pow he.ne', cfuncMSingle_A_ne j k _ hkj]

/-- 单列 `C(A)Y^j` 的范数非零。 -/
theorem normM_C_mul_X_pow_ne_zero (m : ℕ) (hm : 0 < m) {D A : F[X]}
    (hD : D ≠ 0) (hA : A ≠ 0) (j : ℕ) :
    normM m D (Polynomial.C A * Polynomial.X ^ j) ≠ 0 := by
  rw [normM_C_mul_of_ne_zero m D hA, normM_X_pow m hm D j]
  have hsign : (-1 : F[X]) ^ (m * j) ≠ 0 := by
    exact (IsUnit.pow _ isUnit_neg_one).ne_zero
  have hD' : -D ≠ 0 := neg_ne_zero.mpr hD
  exact mul_ne_zero (pow_ne_zero m hA)
    (mul_ne_zero hsign (pow_ne_zero j hD'))

/-- **单列 Frobenius 扭幂的精确范数次数**。 -/
theorem natDegree_normM_frobM_cfuncMSingle
    {m d e q : ℕ} (hm : 0 < m) (he : e = m * q + 1) (he0 : 0 < e)
    {D : F[X]} (hD : D ≠ 0) (hdegD : D.natDegree = d)
    {j : Fin m} {A : F[X]} (hA : A ≠ 0) :
    (normM m D (cfuncMPoly (frobM D e (cfuncMSingle (D := D) j A)))).natDegree
      = e * (j.val * d + m * A.natDegree) := by
  have hBne : D ^ kummerFrobDPow m e j.val * A ^ e ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hD) (pow_ne_zero _ hA)
  rw [frobM_cfuncMSingle he0, cfuncMPoly_cfuncMSingle,
    natDegree_normM_C_mul_X_pow m hm hD hBne j.val]
  have hBdeg : (D ^ kummerFrobDPow m e j.val * A ^ e).natDegree
      = kummerFrobDPow m e j.val * d + e * A.natDegree := by
    rw [Polynomial.natDegree_mul (pow_ne_zero _ hD) (pow_ne_zero _ hA),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow, hdegD]
  rw [hBdeg, hdegD]
  have hid := kummerFrob_div_identity hm he j.isLt
  calc
    j.val * d + m * (kummerFrobDPow m e j.val * d + e * A.natDegree)
        = (j.val + m * kummerFrobDPow m e j.val) * d
            + e * (m * A.natDegree) := by ring
    _ = (j.val * e) * d + e * (m * A.natDegree) := by rw [hid]
    _ = e * (j.val * d + m * A.natDegree) := by ring

/-- 单列 Frobenius 扭幂的范数非零。 -/
theorem normM_frobM_cfuncMSingle_ne_zero
    {m e q : ℕ} (hm : 0 < m) (he : e = m * q + 1) (he0 : 0 < e)
    {D : F[X]} (hD : D ≠ 0) {j : Fin m} {A : F[X]} (hA : A ≠ 0) :
    normM m D (cfuncMPoly (frobM D e (cfuncMSingle (D := D) j A))) ≠ 0 := by
  rw [frobM_cfuncMSingle he0, cfuncMPoly_cfuncMSingle]
  exact normM_C_mul_X_pow_ne_zero m hm hD
    (mul_ne_zero (pow_ne_zero _ hD) (pow_ne_zero _ hA)) j.val

end Kummer
end FormalDerivativeRiemann
