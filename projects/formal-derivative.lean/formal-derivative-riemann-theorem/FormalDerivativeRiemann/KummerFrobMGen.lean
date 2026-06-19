import FormalDerivativeRiemann.KummerNormDegreeGen
import Mathlib.Algebra.CharP.Lemmas

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的 Frobenius 扭幂与权重（逻辑块 S67）

设 `e=p^E`、`e=mq+1`。对第 `j` 列取 `A_j^e`，由于 `y^{je}` 的循环下标为
`r=(je)%m=j`，需乘入 `D^{⌊je/m⌋}`。本块把该构造写成 `frobM`，证明：

* 曲线点读数：`frobM u(x,y)=u(x,y)^e`（用 `CharP` 的和/差/幂 Frobenius）；
* 列权重上界：`w_r(frobM_j) ≤ e·w_j(A_j)`，其中 `r=j`（因 `e≡1 mod m`）；
* 因而各列原权重 `≤t` 时，扭函数各列权重 `≤e·t`；
* 用 S66 得 `deg Norm(frobM u) ≤ (m−1)d+e·t`。

这里只证明上界；最高权重项的精确次数与非抵消留给 `W≠0` 块。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- `e≡1 mod m` 时，第 `j` 列扭幂所需的 `D` 指数。 -/
def kummerFrobDPow (m e j : ℕ) : ℕ := (j * e) / m

/-- 一般 `m` 的 Frobenius 扭幂：`A_j^e` 乘 `D^{⌊je/m⌋}`，落在第 `j` 列。 -/
noncomputable def frobM {m : ℕ} (D : F[X]) (e : ℕ) (u : CFuncM m D) : CFuncM m D where
  A j := D ^ kummerFrobDPow m e j.val * (u.A j) ^ e

/-- `e=mq+1` 时 `je = j + m·⌊je/m⌋`。 -/
theorem kummerFrob_div_identity {m e q : ℕ} (hm : 0 < m) (he : e = m * q + 1)
    {j : ℕ} (hj : j < m) : j * e = j + m * kummerFrobDPow m e j := by
  have hje : j * e = m * (j * q) + j := by
    rw [he]
    ring
  have hmod : (j * e) % m = j := by
    rw [hje, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hdiv := Nat.mod_add_div (j * e) m
  unfold kummerFrobDPow
  omega

/-- `e=mq+1` 时扭幂的目标列就是 `j`。 -/
theorem kummerFrob_mod_eq {m e q : ℕ} (hm : 0 < m) (he : e = m * q + 1)
    {j : Fin m} : (j.val * e) % m = j.val := by
  have hje : j.val * e = m * (j.val * q) + j.val := by
    rw [he]
    ring
  rw [hje, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

/-- 扭幂前的单项在曲线点上的读数等于 `(A_j y^j)^e`。 -/
theorem eval_frob_column_term {m e q : ℕ} (hm : 0 < m) (he : e = m * q + 1)
    {D : F[X]} {x y : F} (hy : y ^ m = D.eval x) (j : Fin m) (A : F[X]) :
    ((D ^ kummerFrobDPow m e j.val * A ^ e).eval x) * y ^ j.val
      = ((A.eval x) * y ^ j.val) ^ e := by
  have hid := kummerFrob_div_identity hm he j.isLt
  simp only [Polynomial.eval_mul, Polynomial.eval_pow]
  have hD : D.eval x ^ kummerFrobDPow m e j.val
      = y ^ (m * kummerFrobDPow m e j.val) := by
    rw [← hy, ← pow_mul]
  rw [hD]
  calc
    y ^ (m * kummerFrobDPow m e j.val) * A.eval x ^ e * y ^ j.val
        = A.eval x ^ e * y ^ (j.val + m * kummerFrobDPow m e j.val) := by ring
    _ = A.eval x ^ e * y ^ (j.val * e) := by rw [hid]
    _ = (A.eval x * y ^ j.val) ^ e := by rw [mul_pow, pow_mul]

/-- **Frobenius 扭幂在曲线点上的读数**。 -/
theorem cfuncMEval_frobM {m e q p E : ℕ} [Fact p.Prime] [CharP F p]
    (hm : 0 < m) (he : e = m * q + 1) (hpe : e = p ^ E)
    {D : F[X]} (u : CFuncM m D) {x y : F} (hy : y ^ m = D.eval x) :
    cfuncMEval (frobM D e u) x y = (cfuncMEval u x y) ^ e := by
  have he' : p ^ E = m * q + 1 := hpe.symm.trans he
  rw [hpe]
  rw [cfuncMEval, cfuncMEval, sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro j _
  exact eval_frob_column_term hm he' hy j (u.A j)

/-- 扭幂第 `j` 列的权重至多 `e·w_j`。 -/
theorem kummerWeight_frobM_le {m d e q : ℕ} (hm : 0 < m)
    (he : e = m * q + 1) {D : F[X]} (hD : D.natDegree ≤ d)
    (u : CFuncM m D) (j : Fin m) :
    kummerWeight d m j.val ((frobM D e u).A j)
      ≤ e * kummerWeight d m j.val (u.A j) := by
  have hid := kummerFrob_div_identity hm he j.isLt
  have hid' : j.val + m * kummerFrobDPow m e j.val = j.val * e := hid.symm
  have hdeg : (D ^ kummerFrobDPow m e j.val * (u.A j) ^ e).natDegree
      ≤ kummerFrobDPow m e j.val * d + e * (u.A j).natDegree := by
    calc
      (D ^ kummerFrobDPow m e j.val * (u.A j) ^ e).natDegree
          ≤ (D ^ kummerFrobDPow m e j.val).natDegree
              + ((u.A j) ^ e).natDegree := Polynomial.natDegree_mul_le
      _ ≤ kummerFrobDPow m e j.val * d + e * (u.A j).natDegree := by
        exact Nat.add_le_add
          (Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hD))
          Polynomial.natDegree_pow_le
  unfold kummerWeight
  calc
    j.val * d + m * (D ^ kummerFrobDPow m e j.val * (u.A j) ^ e).natDegree
        ≤ j.val * d + m * (kummerFrobDPow m e j.val * d
            + e * (u.A j).natDegree) := Nat.add_le_add_left (Nat.mul_le_mul_left m hdeg) _
    _ = (j.val + m * kummerFrobDPow m e j.val) * d
          + e * (m * (u.A j).natDegree) := by ring
    _ = (j.val * e) * d + e * (m * (u.A j).natDegree) := by rw [hid']
    _ = e * (j.val * d + m * (u.A j).natDegree) := by ring

/-- 各列权重统一不超过 `t` 时，扭幂各列不超过 `e·t`。 -/
theorem kummerWeight_frobM_le_of_le {m d e q t : ℕ} (hm : 0 < m)
    (he : e = m * q + 1) {D : F[X]} (hD : D.natDegree ≤ d)
    {u : CFuncM m D} (hu : ∀ j : Fin m, kummerWeight d m j.val (u.A j) ≤ t)
    (j : Fin m) : kummerWeight d m j.val ((frobM D e u).A j) ≤ e * t :=
  (kummerWeight_frobM_le hm he hD u j).trans (Nat.mul_le_mul_left e (hu j))

/-- **扭幂范数的极点阶上界**：`≤(m−1)d+e·t`。 -/
theorem natDegree_normM_frobM_le {m d e q t : ℕ} (hm : 0 < m)
    (he : e = m * q + 1) {D : F[X]} (hD : D.natDegree ≤ d)
    {u : CFuncM m D} (hu : ∀ j : Fin m, kummerWeight d m j.val (u.A j) ≤ t) :
    (normM m D (cfuncMPoly (frobM D e u))).natDegree ≤ (m - 1) * d + e * t := by
  have hf : ∀ j : Fin m, kummerWeight d m j.val ((frobM D e u).A j) ≤ e * t :=
    kummerWeight_frobM_le_of_le hm he hD hu
  have hmain := natDegree_normM_cfuncM_le_of_weight hm hD hf
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmain

end Kummer
end FormalDerivativeRiemann
