import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.GroupTheory.Nilpotent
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

/-- **$T^3$ 子环因子通道**：若 $B(T^3)=B^3$ 整除 $P=U^3+X^2J^3$，则 $B\mid U$ 且 $B\mid J$。

这是三进制坐标的直接推论：$B^3(U^3+X^2J^3)$ 的商作立方分解后，与
$U^3+X\cdot0^3+X^2J^3$ 比较三个坐标块即得。 -/
theorem cube_dvd_target_of_cube_dvd {B U J : (ZMod 3)[X]}
    (h : B ^ 3 ∣ U ^ 3 + X ^ 2 * J ^ 3) : B ∣ U ∧ B ∣ J := by
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨Q0, Q1, Q2, hQdec⟩ := exists_cube_decomposition Q
  have hEq : (B * Q0) ^ 3 + X * (B * Q1) ^ 3 + X ^ 2 * (B * Q2) ^ 3 =
      U ^ 3 + X * (0 : (ZMod 3)[X]) ^ 3 + X ^ 2 * J ^ 3 := by
    have hleft : (B * Q0) ^ 3 + X * (B * Q1) ^ 3 + X ^ 2 * (B * Q2) ^ 3 =
        B ^ 3 * (Q0 ^ 3 + X * Q1 ^ 3 + X ^ 2 * Q2 ^ 3) := by ring
    rw [hleft, ← hQdec, ← hQ]
    ring
  have huniq := cube_decomposition_unique hEq
  exact ⟨⟨Q0, huniq.1.symm⟩, ⟨Q2, huniq.2.2.symm⟩⟩

/-- 反向：$B\mid U$、$B\mid J$ $\Rightarrow$ $B^3\mid P$。 -/
theorem cube_dvd_target_of_dvd {B U J : (ZMod 3)[X]} (hU : B ∣ U) (hJ : B ∣ J) :
    B ^ 3 ∣ U ^ 3 + X ^ 2 * J ^ 3 := by
  obtain ⟨U1, hU⟩ := hU
  obtain ⟨J1, hJ⟩ := hJ
  refine ⟨U1 ^ 3 + X ^ 2 * J1 ^ 3, ?_⟩
  rw [hU, hJ]
  ring

/-- **$T^3$ 子环因子的精确对应**：$B^3\mid P$ 当且仅当 $B$ 同时整除 $U,J$。 -/
theorem cube_dvd_target_iff {B U J : (ZMod 3)[X]} :
    B ^ 3 ∣ U ^ 3 + X ^ 2 * J ^ 3 ↔ B ∣ U ∧ B ∣ J :=
  ⟨cube_dvd_target_of_cube_dvd, fun h => cube_dvd_target_of_dvd h.1 h.2⟩

/-- **平方表示的显式分解**：若 $J^3=B^6J_1$、$U^3=-J_1A^6$，则
$$P=U^3+T^2J^3=J_1\,(TB^3-A^3)(TB^3+A^3).$$
这正是「$-U/J$ 在 $\mathbb F_3(T^3)$ 中是平方 $\Rightarrow$ $P$ 可约」的代数核：
取 $-U/J=(A^3/B^3)^2$ 即得两条假设。 -/
theorem target_layer_factor_of_square {A B U J J1 : (ZMod 3)[X]}
    (hJ : J ^ 3 = B ^ 6 * J1) (hU : U ^ 3 = - J1 * A ^ 6) :
    U ^ 3 + X ^ 2 * J ^ 3 =
      J1 * (X * B ^ 3 - A ^ 3) * (X * B ^ 3 + A ^ 3) := by
  rw [hJ, hU]
  ring

/-- $TB^3-A^3$ 在奇指数 $1+3\deg B$ 处系数非零。 -/
theorem coeff_X_mul_cube_sub_cube {A B : (ZMod 3)[X]} (hB : B ≠ 0) :
    (X * B ^ 3 - A ^ 3).coeff (1 + 3 * B.natDegree) ≠ 0 := by
  have hB3 : (B ^ 3 : (ZMod 3)[X]) ≠ 0 := pow_ne_zero 3 hB
  rw [coeff_sub, show X * B ^ 3 = X ^ 1 * B ^ 3 from by ring,
    show 1 + 3 * B.natDegree = 3 * B.natDegree + 1 from by omega,
    Polynomial.coeff_X_pow_mul]
  have hA : (A ^ 3).coeff (3 * B.natDegree + 1) = 0 := by
    refine coeff_cube_eq_zero ?_
    omega
  rw [hA, sub_zero, ← natDegree_pow, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hB3

/-- $TB^3+A^3$ 在奇指数 $1+3\deg B$ 处系数非零。 -/
theorem coeff_X_mul_cube_add_cube {A B : (ZMod 3)[X]} (hB : B ≠ 0) :
    (X * B ^ 3 + A ^ 3).coeff (1 + 3 * B.natDegree) ≠ 0 := by
  have hB3 : (B ^ 3 : (ZMod 3)[X]) ≠ 0 := pow_ne_zero 3 hB
  rw [coeff_add, show X * B ^ 3 = X ^ 1 * B ^ 3 from by ring,
    show 1 + 3 * B.natDegree = 3 * B.natDegree + 1 from by omega,
    Polynomial.coeff_X_pow_mul]
  have hA : (A ^ 3).coeff (3 * B.natDegree + 1) = 0 := by
    refine coeff_cube_eq_zero ?_
    omega
  rw [hA, add_zero, ← natDegree_pow, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hB3

/-- $TB^3-A^3$ 不是单位（$B\ne0$）。 -/
theorem not_isUnit_X_mul_cube_sub {A B : (ZMod 3)[X]} (hB : B ≠ 0) :
    ¬ IsUnit (X * B ^ 3 - A ^ 3) := by
  intro hu
  have hdeg : (X * B ^ 3 - A ^ 3).degree = 0 := (isUnit_iff_degree_eq_zero).mp hu
  have hnat : (X * B ^ 3 - A ^ 3).natDegree = 0 := natDegree_eq_of_degree_eq_some hdeg
  have hle := le_natDegree_of_ne_zero (coeff_X_mul_cube_sub_cube (A := A) (B := B) hB)
  omega

/-- $TB^3+A^3$ 不是单位（$B\ne0$）。 -/
theorem not_isUnit_X_mul_cube_add {A B : (ZMod 3)[X]} (hB : B ≠ 0) :
    ¬ IsUnit (X * B ^ 3 + A ^ 3) := by
  intro hu
  have hdeg : (X * B ^ 3 + A ^ 3).degree = 0 := (isUnit_iff_degree_eq_zero).mp hu
  have hnat : (X * B ^ 3 + A ^ 3).natDegree = 0 := natDegree_eq_of_degree_eq_some hdeg
  have hle := le_natDegree_of_ne_zero (coeff_X_mul_cube_add_cube (A := A) (B := B) hB)
  omega

/-- **平方表示导致可约**：若 $J^3=B^6J_1$、$U^3=-J_1A^6$ 且 $B\ne0$，则
$P=U^3+T^2J^3$ 不可约必假。 -/
theorem not_irreducible_of_square_representation {A B U J J1 : (ZMod 3)[X]}
    (hB : B ≠ 0) (hJ : J ^ 3 = B ^ 6 * J1) (hU : U ^ 3 = - J1 * A ^ 6) :
    ¬ Irreducible (U ^ 3 + X ^ 2 * J ^ 3) := by
  intro hirr
  have hfac : U ^ 3 + X ^ 2 * J ^ 3 =
      (X * B ^ 3 - A ^ 3) * (J1 * (X * B ^ 3 + A ^ 3)) := by
    rw [target_layer_factor_of_square hJ hU]
    ring
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · exact not_isUnit_X_mul_cube_sub (A := A) (B := B) hB hu
  · exact not_isUnit_X_mul_cube_add (A := A) (B := B) hB
      (isUnit_of_mul_isUnit_right hu)

/-- $TA^3-B^3$ 型：$A^3-XB^3$ 不是单位（$B\ne0$）。 -/
theorem not_isUnit_cube_sub_X_mul_cube {A B : (ZMod 3)[X]} (hB : B ≠ 0) :
    ¬ IsUnit (A ^ 3 - X * B ^ 3) := by
  intro hu
  have hdeg : (A ^ 3 - X * B ^ 3).degree = 0 := (isUnit_iff_degree_eq_zero).mp hu
  have hnat : (A ^ 3 - X * B ^ 3).natDegree = 0 := natDegree_eq_of_degree_eq_some hdeg
  have hcoeff : (A ^ 3 - X * B ^ 3).coeff (1 + 3 * B.natDegree) ≠ 0 := by
    rw [coeff_sub, show X * B ^ 3 = X ^ 1 * B ^ 3 from by ring,
      show 1 + 3 * B.natDegree = 3 * B.natDegree + 1 from by omega,
      Polynomial.coeff_X_pow_mul]
    have hA : (A ^ 3).coeff (3 * B.natDegree + 1) = 0 := by
      refine coeff_cube_eq_zero ?_
      omega
    rw [hA, zero_sub, ← natDegree_pow, coeff_natDegree]
    exact neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr (pow_ne_zero 3 hB))
  have hle := le_natDegree_of_ne_zero hcoeff
  omega

/-- **第二端的平方表示分解**：若 $J^3=B^6J_1$、$W^3=J_1A^6$，则
$$W^3-T^2J^3=J_1\,(A^3-TB^3)(A^3+TB^3).$$
这是第一端 `target_layer_factor_of_square` 的镜像（层部反号）。 -/
theorem second_end_factor_of_square {A B W J J1 : (ZMod 3)[X]}
    (hJ : J ^ 3 = B ^ 6 * J1) (hW : W ^ 3 = J1 * A ^ 6) :
    W ^ 3 - X ^ 2 * J ^ 3 = J1 * (A ^ 3 - X * B ^ 3) * (A ^ 3 + X * B ^ 3) := by
  rw [hJ, hW]
  ring

/-- **第二端的平方表示导致可约**：若 $J^3=B^6J_1$、$W^3=J_1A^6$ 且 $B\ne0$，则
$Q=W^3-T^2J^3$ 不可约必假。 -/
theorem not_irreducible_of_square_representation_second {A B W J J1 : (ZMod 3)[X]}
    (hB : B ≠ 0) (hJ : J ^ 3 = B ^ 6 * J1) (hW : W ^ 3 = J1 * A ^ 6) :
    ¬ Irreducible (W ^ 3 - X ^ 2 * J ^ 3) := by
  intro hirr
  have hfac : W ^ 3 - X ^ 2 * J ^ 3 =
      (A ^ 3 - X * B ^ 3) * (J1 * (X * B ^ 3 + A ^ 3)) := by
    rw [second_end_factor_of_square hJ hW]
    ring
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · exact not_isUnit_cube_sub_X_mul_cube (A := A) (B := B) hB hu
  · exact not_isUnit_X_mul_cube_add (A := A) (B := B) hB
      (isUnit_of_mul_isUnit_right hu)

/-- **公共因子导致可约**：若非常数 $B$ 同时整除 $U,J$，则
$P=U^3+T^2J^3=B\cdot\bigl(B^2((U/B)^3+T^2(J/B)^3)\bigr)$ 是非平凡分解。 -/
theorem not_irreducible_of_common_factor {B U J : (ZMod 3)[X]}
    (hB : B ≠ 0) (hBdeg : 0 < B.natDegree) (hBU : B ∣ U) (hBJ : B ∣ J) :
    ¬ Irreducible (U ^ 3 + X ^ 2 * J ^ 3) := by
  obtain ⟨U1, hU⟩ := hBU
  obtain ⟨J1, hJ⟩ := hBJ
  have hfac : U ^ 3 + X ^ 2 * J ^ 3 =
      B * (B ^ 2 * (U1 ^ 3 + X ^ 2 * J1 ^ 3)) := by
    rw [hU, hJ]
    ring
  intro hirr
  rcases hirr.isUnit_or_isUnit hfac with hu | hu
  · have hdegpos : 0 < B.degree := by
      rw [← natDegree_pos_iff_degree_pos]
      exact hBdeg
    have hdeg0 : B.degree = 0 := (isUnit_iff_degree_eq_zero).mp hu
    exact absurd hdeg0 (ne_of_gt hdegpos)
  · rcases eq_or_ne (U1 ^ 3 + X ^ 2 * J1 ^ 3) 0 with hzero | hne
    · rw [hzero, mul_zero] at hu
      exact hu.ne_zero rfl
    · have hdeg0 : (B ^ 2 * (U1 ^ 3 + X ^ 2 * J1 ^ 3)).degree = 0 :=
        (isUnit_iff_degree_eq_zero).mp hu
      have hnat0 : (B ^ 2 * (U1 ^ 3 + X ^ 2 * J1 ^ 3)).natDegree = 0 :=
        natDegree_eq_of_degree_eq_some hdeg0
      have hB2 : (B ^ 2 : (ZMod 3)[X]) ≠ 0 := pow_ne_zero 2 hB
      have hdegprod : (B ^ 2 * (U1 ^ 3 + X ^ 2 * J1 ^ 3)).natDegree =
          (B ^ 2).natDegree + (U1 ^ 3 + X ^ 2 * J1 ^ 3).natDegree :=
        natDegree_mul hB2 hne
      have hB2deg : (B ^ 2).natDegree = 2 * B.natDegree := by rw [natDegree_pow]
      omega

end FormalDerivativeParity
