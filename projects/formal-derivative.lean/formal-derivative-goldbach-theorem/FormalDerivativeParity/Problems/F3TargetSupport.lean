import Mathlib
import FormalDerivativeParity.Problems.PolynomialCubeDerivative

/-!
# §7.3 目标层的三进制坐标（桥接块）

`PolynomialCubeDerivative` 已给出一般三元组
$A^3+X B^3+X^2C^3$ 的三进制坐标：
$$[T^{3i}]=A_i,\qquad [T^{3i+1}]=B_i,\qquad [T^{3i+2}]=C_i.$$
本模块把它应用到目标层。由特征三的 Frobenius 塌缩 $U^3=U(T^3)$，
$$P=T^2J^3+U^3=U^3+X^2J^3,\qquad
Q=H^3-P=(H-U)^3+X^2(-J)^3.$$
因此两端的坐标完全由 $(H,U,J)$ 读出：
$$[T^{3i}]P=U_i,\quad [T^{3i+1}]P=0,\quad [T^{3i+2}]P=J_i;$$
$$[T^{3i}]Q=H_i-U_i,\quad [T^{3i+1}]Q=0,\quad [T^{3i+2}]Q=-J_i.$$
特别地，$T^{3i+1}$ 层消失，$T^{3i+2}$ 层由目标 $J$ 固定、与扰动 $U$ 无关，
而 $T^{3i}$ 层对 $U$ 线性。这是把正性问题化为「固定 $2$ 层、在 $0$ 层线性选择」
的结构入口。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- $Q=H^3-(T^2J^3+U^3)$ 的三元组形式 $(H-U)^3+T^2(-J)^3$。 -/
theorem target_layer_Q_eq (H J U : (ZMod 3)[X]) :
    H ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3) =
      (H - U) ^ 3 + X ^ 2 * (-J) ^ 3 := by
  have h : (H - U : (ZMod 3)[X]) = H + (-U) := by ring
  rw [h, add_cube]
  ring

/-- $[T^{3i}]P=U_i$。 -/
theorem target_layer_coeff_three_mul (J U : (ZMod 3)[X]) (i : ℕ) :
    (X ^ 2 * J ^ 3 + U ^ 3).coeff (3 * i) = U.coeff i := by
  have h := coeff_three_mul (A := U) (B := 0) (C := J) i
  simpa [add_comm, add_left_comm, add_assoc] using h

/-- $[T^{3i+1}]P=0$。 -/
theorem target_layer_coeff_three_mul_add_one (J U : (ZMod 3)[X]) (i : ℕ) :
    (X ^ 2 * J ^ 3 + U ^ 3).coeff (3 * i + 1) = 0 := by
  have h := coeff_three_mul_add_one (A := U) (B := 0) (C := J) i
  simpa [add_comm, add_left_comm, add_assoc] using h

/-- $[T^{3i+2}]P=J_i$：$2$ 层由目标固定。 -/
theorem target_layer_coeff_three_mul_add_two (J U : (ZMod 3)[X]) (i : ℕ) :
    (X ^ 2 * J ^ 3 + U ^ 3).coeff (3 * i + 2) = J.coeff i := by
  have h := coeff_three_k_add_two (A := U) (B := 0) (K := J) i
  simpa [add_comm, add_left_comm, add_assoc] using h

/-- $[T^{3i}]Q=H_i-U_i$。 -/
theorem target_layer_Q_coeff_three_mul (H J U : (ZMod 3)[X]) (i : ℕ) :
    (H ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff (3 * i) = H.coeff i - U.coeff i := by
  rw [target_layer_Q_eq]
  have h := coeff_three_mul (A := H - U) (B := 0) (C := -J) i
  simpa [coeff_sub] using h

/-- $[T^{3i+1}]Q=0$。 -/
theorem target_layer_Q_coeff_three_mul_add_one (H J U : (ZMod 3)[X]) (i : ℕ) :
    (H ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff (3 * i + 1) = 0 := by
  rw [target_layer_Q_eq]
  have h := coeff_three_mul_add_one (A := H - U) (B := 0) (C := -J) i
  simpa using h

/-- $[T^{3i+2}]Q=-J_i$：$2$ 层同样由目标固定。 -/
theorem target_layer_Q_coeff_three_mul_add_two (H J U : (ZMod 3)[X]) (i : ℕ) :
    (H ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff (3 * i + 2) = - J.coeff i := by
  rw [target_layer_Q_eq]
  have h := coeff_three_k_add_two (A := H - U) (B := 0) (K := -J) i
  simpa using h

end FormalDerivativeParity
