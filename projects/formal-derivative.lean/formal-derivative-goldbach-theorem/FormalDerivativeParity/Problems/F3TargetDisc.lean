import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import FormalDerivativeParity.Problems.F3TargetLayer
import FormalDerivativeParity.Problems.F3LayerObstruction

/-!
# §7.3 目标生成层的判别式公式

设 $A=T^2J^3$（$\deg J=h-1$、$J$ 首一），$P=A+U^3$（$\deg U<h$、$U(0)=-1$），
$m=3h-1$。本模块证明
$$\operatorname{disc}(P)=\operatorname{Res}(U,J).$$
推导分三步（$h$ 奇、$m\equiv2\pmod4$）：

* $P'=-TJ^3$（`target_layer_derivative`）；
* $P\equiv U^3\pmod J$ 与次数裁剪给出 $\operatorname{Res}(P,J)=\operatorname{Res}(U,J)^3$；
* $\operatorname{Res}(P,P')=-P(0)\operatorname{Res}(P,J)^3=-\operatorname{Res}(U,J)^9$，
  再乘判别式符号得 $\operatorname{disc}(P)=\operatorname{Res}(U,J)^9$，而 $\mathbb F_3$ 中 $r^9=r$。

**机制结论**：单项式层对应 $J=T^{h-1}$，$\operatorname{Res}(U,T^{h-1})=U(0)^{h-1}=1$，
判别式被强制为 $1$；目标层的 $J=T^{h-1}-1$ 让 $\operatorname{Res}(U,J)$ 可变（$h=9$ 的
$V=1$ 恰给出 $2$）。这就是换层绕开判别式障碍的代数原因，也给出 $P$ 不可约的必要条件
$\operatorname{Res}(U,J)=2$（非平方）。

**第二端（提交后补）**：$Q=H^3-P$ 与 $P$ 共享同一层结构——
$Q=(H-U)^3-T^2J^3$（`second_end_eq`），判别式镜像公式
$\operatorname{disc}(Q)=Q(0)\operatorname{Res}(H-U,J)=(a+1)\operatorname{Res}(H-U,J)$
（`second_layer_discr`、`second_layer_discr_eval`，$h\equiv1\pmod4$）。
两端判别式都由同一共享参数 $U$ 的两个剩余式给出。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- **目标层的判别式公式**：$J$ 首一 $\deg J=h-1$、$\deg U<h$、$U(0)=-1$、
$h$ 奇、$m=3h-1\equiv2\pmod4$ 时
$\operatorname{disc}(T^2J^3+U^3)=\operatorname{Res}(U,J)$。 -/
theorem target_layer_discr {h : ℕ} (hh : 0 < h) (hodd : Odd h)
    (hme : Even (3 * h - 1))
    (hoddm : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {J U : (ZMod 3)[X]} (hJ : J.Monic) (hJdeg : J.natDegree = h - 1)
    (hU : U.natDegree < h) (hU0 : U.eval 0 = -1) :
    (X ^ 2 * J ^ 3 + U ^ 3).discr =
      Polynomial.resultant U J U.natDegree (h - 1) := by
  have hJ0 : J ≠ 0 := hJ.ne_zero
  have hU0' : U ≠ 0 := by
    intro hzero
    rw [hzero] at hU0
    simp at hU0
  have hneven : Even (h - 1) := Nat.Odd.sub_odd hodd odd_one
  have hUle : U.natDegree ≤ h - 1 := by omega
  have hX0 : (X : (ZMod 3)[X]) ≠ 0 := X_ne_zero
  -- 次数账
  have hJ3deg : (J ^ 3 : (ZMod 3)[X]).natDegree = 3 * (h - 1) := by
    rw [natDegree_pow, hJdeg]
  have hXJ3deg : (X * J ^ 3 : (ZMod 3)[X]).natDegree = 1 + 3 * (h - 1) := by
    rw [natDegree_mul hX0 (pow_ne_zero 3 hJ0), natDegree_X, hJ3deg]
  have hX2J2deg : (X ^ 2 * J ^ 2 : (ZMod 3)[X]).natDegree = 2 + 2 * (h - 1) := by
    rw [natDegree_mul (pow_ne_zero 2 hX0) (pow_ne_zero 2 hJ0),
      natDegree_X_pow, natDegree_pow, hJdeg]
  have hX2J3deg : (X ^ 2 * J ^ 3 : (ZMod 3)[X]).natDegree = 3 * h - 1 := by
    rw [natDegree_mul (pow_ne_zero 2 hX0) (pow_ne_zero 3 hJ0),
      natDegree_X_pow, hJ3deg]
    omega
  have hU3deg : (U ^ 3 : (ZMod 3)[X]).natDegree = 3 * U.natDegree := by
    rw [natDegree_pow]
  have hU3le : (U ^ 3 : (ZMod 3)[X]).natDegree ≤ 3 * h - 3 := by
    rw [hU3deg]
    omega
  -- P 的首一性、次数与常数项
  have hnat_lt : (U ^ 3).natDegree < (X ^ 2 * J ^ 3 : (ZMod 3)[X]).natDegree := by
    rw [hX2J3deg, hU3deg]
    omega
  have hmonic : (X ^ 2 * J ^ 3 + U ^ 3).Monic := by
    have hdeg_lt : (U ^ 3).degree < (X ^ 2 * J ^ 3 : (ZMod 3)[X]).degree := by
      rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero 2 hX0) (pow_ne_zero 3 hJ0))]
      exact (natDegree_lt_iff_degree_lt
        (n := (X ^ 2 * J ^ 3 : (ZMod 3)[X]).natDegree) (pow_ne_zero 3 hU0')).mp hnat_lt
    rw [Monic, add_comm, leadingCoeff_add_of_degree_lt hdeg_lt, leadingCoeff_mul,
      leadingCoeff_X_pow, leadingCoeff_pow, hJ, one_pow, mul_one]
  have hdeg : (X ^ 2 * J ^ 3 + U ^ 3).natDegree = 3 * h - 1 := by
    have hlt : (U ^ 3).natDegree < (X ^ 2 * J ^ 3 : (ZMod 3)[X]).natDegree := by
      rw [hX2J3deg, hU3deg]
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, hX2J3deg]
  have hP0 : (X ^ 2 * J ^ 3 + U ^ 3).eval 0 = -1 := by
    simp only [eval_add, eval_mul, eval_pow, eval_X, hU0, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul, zero_add]
    ring
  have hcoeff0 : (X ^ 2 * J ^ 3 + U ^ 3).coeff 0 = -1 := by
    rw [coeff_zero_eq_eval_zero]
    exact hP0
  have hderiv : (X ^ 2 * J ^ 3 + U ^ 3).derivative = - (X * J ^ 3) :=
    (target_layer_derivative (J := J) (a := 0) (U := U)).1
  -- (1) Res(P, J) = Res(U, J)^3
  have hPform : X ^ 2 * J ^ 3 + U ^ 3 = U ^ 3 + J * (X ^ 2 * J ^ 2) := by ring
  have hPJ : Polynomial.resultant (X ^ 2 * J ^ 3 + U ^ 3) J (3 * h - 1) (h - 1) =
      (Polynomial.resultant U J U.natDegree (h - 1)) ^ 3 := by
    rw [hPform]
    have h1 : Polynomial.resultant (U ^ 3 + J * (X ^ 2 * J ^ 2)) J (3 * h - 1) (h - 1) =
        Polynomial.resultant (U ^ 3) J (3 * h - 1) (h - 1) := by
      refine resultant_add_mul_left (f := U ^ 3) (g := J) (p := X ^ 2 * J ^ 2)
        (m := 3 * h - 1) (n := h - 1) ?_ ?_
      · rw [hX2J2deg]
        omega
      · rw [hJdeg]
    rw [h1]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
      (le_trans hU3le (by omega : 3 * h - 3 ≤ 3 * h - 1))
    rw [hk]
    rw [resultant_add_left_deg (f := U ^ 3) (g := J) (m := (U ^ 3).natDegree) (k := k)
      (n := h - 1) le_rfl]
    have hsign : (-1 : ZMod 3) ^ ((h - 1) * k) = 1 :=
      (hneven.mul_right k).neg_one_pow
    have hcoeffJ : J.coeff (h - 1) = 1 := by
      rw [← hJdeg]
      exact hJ.coeff_natDegree
    rw [hsign, hcoeffJ]
    simp only [one_pow, one_mul]
    rw [resultant_pow_left (f := U) (g := J) (m := 3) (n := h - 1)
      (pow_ne_zero 3 (leadingCoeff_ne_zero.mpr hU0')) (by rw [hJdeg])]
  -- (2) Res(P, X) = P(0) = -1
  have hPX : Polynomial.resultant (X ^ 2 * J ^ 3 + U ^ 3) X (3 * h - 1) 1 = -1 := by
    have hX := resultant_X_pow_right (f := X ^ 2 * J ^ 3 + U ^ 3) (m := 3 * h - 1) (n := 1)
      (by rw [hdeg])
    rw [pow_one] at hX
    rw [hX, hcoeff0]
    have hm1 : (-1 : ZMod 3) ^ ((3 * h - 1) * 1) = 1 := by
      rw [mul_one]
      exact hme.neg_one_pow
    rw [hm1, one_mul, pow_one]
  -- (3) Res(P, X * J^3) = - Res(P,J)^3
  have hXJ3 : Polynomial.resultant (X ^ 2 * J ^ 3 + U ^ 3) (X * J ^ 3)
      (3 * h - 1) (3 * h - 2) =
      - (Polynomial.resultant (X ^ 2 * J ^ 3 + U ^ 3) J (3 * h - 1) (h - 1)) ^ 3 := by
    have hmul := resultant_mul_right (f := X ^ 2 * J ^ 3 + U ^ 3) (g₁ := X) (g₂ := J ^ 3)
      (m := 3 * h - 1) (by rw [hdeg])
    rw [natDegree_X, hJ3deg, show 1 + 3 * (h - 1) = 3 * h - 2 from by omega] at hmul
    rw [hmul, hPX]
    have hpow := resultant_pow_right (f := X ^ 2 * J ^ 3 + U ^ 3) (g := J) (n := 3)
      (m := 3 * h - 1) (by rw [hdeg]) (by rw [hJ]; norm_num)
    rw [hJ3deg, hJdeg] at hpow
    rw [hpow]
    ring
  -- (4) Res(P, P') = - Res(U,J)^9
  have hPP : Polynomial.resultant (X ^ 2 * J ^ 3 + U ^ 3)
      (X ^ 2 * J ^ 3 + U ^ 3).derivative (3 * h - 1) (3 * h - 1 - 1) =
      - (Polynomial.resultant U J U.natDegree (h - 1)) ^ 9 := by
    rw [hderiv]
    rw [show - (X * J ^ 3) = C (-1) * (X * J ^ 3) from by simp]
    rw [resultant_C_mul_right]
    rw [show (-1 : ZMod 3) ^ (3 * h - 1) = 1 from hme.neg_one_pow, one_mul]
    rw [show 3 * h - 1 - 1 = 3 * h - 2 from by omega, hXJ3, hPJ]
    ring
  -- (5) 判别式 = Res(U,J)^9 = Res(U,J)
  have hdegpos : 0 < (X ^ 2 * J ^ 3 + U ^ 3).degree := by
    rw [← natDegree_pos_iff_degree_pos]
    rw [hdeg]
    omega
  have hrd := resultant_deriv (f := X ^ 2 * J ^ 3 + U ^ 3) hdegpos
  rw [hdeg, hmonic, hPP, hoddm.neg_one_pow] at hrd
  rw [mul_one, neg_one_mul] at hrd
  have hdisc : (X ^ 2 * J ^ 3 + U ^ 3).discr =
      (Polynomial.resultant U J U.natDegree (h - 1)) ^ 9 := by
    linear_combination hrd
  rw [hdisc]
  have hcube := zmod3_cube_self (Polynomial.resultant U J U.natDegree (h - 1))
  rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, hcube, hcube]

/-- **单项式层是 $J=T^{h-1}$ 的特例**：判别式恒为 $1$，不随 $U$ 改变。 -/
theorem monomial_layer_discr {h : ℕ} (hh : 0 < h) (hodd : Odd h)
    (hme : Even (3 * h - 1))
    (hoddm : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {U : (ZMod 3)[X]} (hU : U.natDegree < h) (hU0 : U.eval 0 = -1) :
    (X ^ (3 * h - 1) + U ^ 3).discr = 1 := by
  have hneven : Even (h - 1) := Nat.Odd.sub_odd hodd odd_one
  have hXmonic : (X ^ (h - 1) : (ZMod 3)[X]).Monic := monic_X_pow (h - 1)
  have hXdeg : (X ^ (h - 1) : (ZMod 3)[X]).natDegree = h - 1 := by simp
  have hd := target_layer_discr hh hodd hme hoddm hXmonic hXdeg hU hU0
  have hXform : (X ^ 2 * (X ^ (h - 1)) ^ 3 : (ZMod 3)[X]) = X ^ (3 * h - 1) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hres : Polynomial.resultant U (X ^ (h - 1)) U.natDegree (h - 1) = 1 := by
    rw [resultant_X_pow_right (f := U) (m := U.natDegree) (n := h - 1) le_rfl]
    rw [show (-1 : ZMod 3) ^ (U.natDegree * (h - 1)) = 1 from
      (hneven.mul_left U.natDegree).neg_one_pow]
    have hc : U.coeff 0 = -1 := by
      rw [coeff_zero_eq_eval_zero]
      exact hU0
    rw [hc, show (-1 : ZMod 3) ^ (h - 1) = 1 from hneven.neg_one_pow, mul_one]
  rw [hXform, hres] at hd
  exact hd

/-- **$h=9^t$ 目标族的判别式公式**：$\operatorname{disc}(P)=\operatorname{Res}(U,T^{9^t-1}-1)$。 -/
theorem target_layer_discr_nine_pow (t : ℕ) (ht : 0 < t) {U : (ZMod 3)[X]}
    (hU : U.natDegree < 9 ^ t) (hU0 : U.eval 0 = -1) :
    (X ^ 2 * (X ^ (9 ^ t - 1) - 1) ^ 3 + U ^ 3).discr =
      Polynomial.resultant U (X ^ (9 ^ t - 1) - 1) U.natDegree (9 ^ t - 1) := by
  obtain ⟨hodd, hme, hoddm⟩ := parity_nine_pow t
  have hpow : 0 < 9 ^ t - 1 := by
    have h9 : 1 < 9 ^ t := Nat.one_lt_pow (by omega) (by norm_num)
    omega
  have hJ : (X ^ (9 ^ t - 1) - 1 : (ZMod 3)[X]).Monic := monic_X_pow_sub_one hpow.ne'
  have hJdeg : (X ^ (9 ^ t - 1) - 1 : (ZMod 3)[X]).natDegree = 9 ^ t - 1 := by
    simpa using natDegree_X_pow_sub_C (R := ZMod 3) (n := 9 ^ t - 1) (a := (1 : ZMod 3))
  exact target_layer_discr (by positivity) hodd hme hoddm hJ hJdeg hU hU0

/-- 特征三中 $(H-U)^3=H^3-U^3$。 -/
theorem sub_cube_eq (H U : (ZMod 3)[X]) : (H - U) ^ 3 = H ^ 3 - U ^ 3 := by
  rw [sub_pow_char]

/-- **第二端的层形式**：$Q=H^3-(T^2J^3+U^3)=(H-U)^3-T^2J^3$。
两端共享参数：$P$ 的立方部是 $U$，$Q$ 的立方部是 $H-U$，层部反号。 -/
theorem second_end_eq (H U J : (ZMod 3)[X]) :
    H ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3) = (H - U) ^ 3 - X ^ 2 * J ^ 3 := by
  rw [sub_cube_eq]
  ring

/-- **第二端判别式**：$Q=(TJ+Ca)^3-(T^2J^3+U^3)$，$J$ 首一 $\deg J=h-1$、$\deg U<h$、
$U(0)=-1$、$h$ 奇且 $h\equiv1\pmod4$ 时 $\operatorname{disc}(Q)=Q(0)\operatorname{Res}(H-U,J)$。
这是 `target_layer_discr`（$P$ 端）的镜像；两端判别式都由共享参数 $U$ 的剩余式给出。 -/
theorem second_layer_discr {h : ℕ} (hh : 0 < h) (hodd : Odd h)
    (hN : Odd ((3 * h) * (3 * h - 1) / 2))
    {a : ZMod 3} {J U : (ZMod 3)[X]} (hJ : J.Monic) (hJdeg : J.natDegree = h - 1)
    (hU : U.natDegree < h) (hU0 : U.eval 0 = -1) :
    ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).discr =
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff 0 *
        Polynomial.resultant ((X * J + C a) - U) J ((X * J + C a) - U).natDegree (h - 1) := by
  have hJ0 : J ≠ 0 := hJ.ne_zero
  have hX0 : (X : (ZMod 3)[X]) ≠ 0 := X_ne_zero
  have hU0ne : U ≠ 0 := by
    intro h; rw [h] at hU0; simp at hU0
  -- H = X*J + C a 的次数与首一性
  have hXJdeg : (X * J : (ZMod 3)[X]).natDegree = h := by
    rw [natDegree_mul hX0 hJ0, natDegree_X, hJdeg]
    omega
  have hCa_lt : (C a : (ZMod 3)[X]).natDegree < (X * J : (ZMod 3)[X]).natDegree := by
    rw [natDegree_C, hXJdeg]
    omega
  have hHdeg : (X * J + C a : (ZMod 3)[X]).natDegree = h := by
    rw [natDegree_add_eq_left_of_natDegree_lt hCa_lt, hXJdeg]
  have hHne : (X * J + C a : (ZMod 3)[X]) ≠ 0 := by
    intro h
    have hd : (X * J + C a : (ZMod 3)[X]).natDegree = 0 := by rw [h]; simp
    rw [hHdeg] at hd
    omega
  have hHmonic : (X * J + C a : (ZMod 3)[X]).Monic := by
    rw [Monic, add_comm, leadingCoeff_add_of_degree_lt]
    · rw [leadingCoeff_mul, leadingCoeff_X, one_mul, hJ]
    · rw [degree_eq_natDegree (mul_ne_zero hX0 hJ0), hXJdeg]
      have hle : (C a : (ZMod 3)[X]).degree ≤ 0 := degree_C_le
      have hlt : (0 : WithBot ℕ) < (↑h : WithBot ℕ) := by exact_mod_cast hh
      exact lt_of_le_of_lt hle hlt
  -- W = H - U 的次数、首一性
  have hWdeg : ((X * J + C a) - U).natDegree = h := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact hHdeg
    · rw [hHdeg]; exact hU
  have hWmonic : ((X * J + C a) - U).Monic := by
    have hdeg_lt : (U : (ZMod 3)[X]).degree < (X * J + C a : (ZMod 3)[X]).degree := by
      rw [degree_eq_natDegree hU0ne, degree_eq_natDegree hHne, hHdeg]
      exact_mod_cast hU
    rw [Monic, leadingCoeff_sub_of_degree_lt hdeg_lt]
    exact hHmonic
  have hW3deg : (((X * J + C a) - U) ^ 3 : (ZMod 3)[X]).natDegree = 3 * h := by
    rw [natDegree_pow, hWdeg]
  -- Q 的次数、首一性、常数项、导数
  have hX2J3deg : (X ^ 2 * J ^ 3 : (ZMod 3)[X]).natDegree = 3 * h - 1 := by
    rw [natDegree_mul (pow_ne_zero 2 hX0) (pow_ne_zero 3 hJ0), natDegree_X_pow,
      natDegree_pow, hJdeg]
    omega
  have hU3deg : (U ^ 3 : (ZMod 3)[X]).natDegree = 3 * U.natDegree := by
    rw [natDegree_pow]
  have hlowdeg : (X ^ 2 * J ^ 3 + U ^ 3 : (ZMod 3)[X]).natDegree = 3 * h - 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact hX2J3deg
    · rw [hX2J3deg, hU3deg]; omega
  have hlowne : (X ^ 2 * J ^ 3 + U ^ 3 : (ZMod 3)[X]) ≠ 0 := by
    intro h
    have hd : (X ^ 2 * J ^ 3 + U ^ 3 : (ZMod 3)[X]).natDegree = 0 := by rw [h]; simp
    rw [hlowdeg] at hd
    omega
  have hQdeg : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).natDegree = 3 * h := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_pow, hHdeg]
    · rw [natDegree_neg, hlowdeg]
      rw [natDegree_pow, hHdeg]
      omega
  have hH3ne : ((X * J + C a) ^ 3 : (ZMod 3)[X]) ≠ 0 := pow_ne_zero 3 hHne
  have hQne : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3) : (ZMod 3)[X]) ≠ 0 := by
    intro h
    have hd : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).natDegree = 0 := by rw [h]; simp
    rw [hQdeg] at hd
    omega
  have hQmonic : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).Monic := by
    have hdeg_lt : (X ^ 2 * J ^ 3 + U ^ 3 : (ZMod 3)[X]).degree <
        ((X * J + C a) ^ 3 : (ZMod 3)[X]).degree := by
      rw [degree_eq_natDegree hlowne, degree_eq_natDegree hH3ne, hlowdeg, natDegree_pow, hHdeg]
      exact_mod_cast (show 3 * h - 1 < 3 * h by omega)
    rw [Monic, leadingCoeff_sub_of_degree_lt hdeg_lt]
    exact hHmonic.pow 3
  have hQ0 : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff 0 = a + 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C, hU0, zero_mul, zero_add,
      zero_pow (by norm_num : 2 ≠ 0)]
    rw [zmod3_cube_self a]
    norm_num
  have hQderiv : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).derivative = X * J ^ 3 :=
    (target_layer_derivative (J := J) (a := a) (U := U)).2
  have h3hodd : Odd (3 * h) := (show Odd 3 by decide).mul hodd
  -- (1) Res(Q, J) = Res(W, J)^3
  have hQJ : Polynomial.resultant
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) J (3 * h) (h - 1) =
      (Polynomial.resultant ((X * J + C a) - U) J ((X * J + C a) - U).natDegree (h - 1)) ^ 3 := by
    have hform : (X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3) =
        ((X * J + C a) - U) ^ 3 + J * (-(X ^ 2 * J ^ 2)) := by
      rw [second_end_eq]
      ring
    rw [hform]
    have h1 : Polynomial.resultant (((X * J + C a) - U) ^ 3 + J * (-(X ^ 2 * J ^ 2))) J
        (3 * h) (h - 1) =
        Polynomial.resultant (((X * J + C a) - U) ^ 3) J (3 * h) (h - 1) := by
      refine resultant_add_mul_left (f := ((X * J + C a) - U) ^ 3) (g := J)
        (p := -(X ^ 2 * J ^ 2)) (m := 3 * h) (n := h - 1) ?_ ?_
      · rw [natDegree_neg, natDegree_mul (pow_ne_zero 2 hX0) (pow_ne_zero 2 hJ0),
          natDegree_X_pow, natDegree_pow, hJdeg]
        omega
      · rw [hJdeg]
    rw [h1, ← hW3deg]
    rw [resultant_pow_left (f := (X * J + C a) - U) (g := J) (m := 3) (n := h - 1)]
    · rw [hWmonic, one_pow]
      exact one_ne_zero
    · rw [hJdeg]
  -- (2) Res(Q, X) = -Q(0)（3h 为奇数）
  have hQX : Polynomial.resultant
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) X (3 * h) 1 =
      - ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff 0 := by
    have hX := resultant_X_pow_right
      (f := (X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) (m := 3 * h) (n := 1)
      (by rw [hQdeg])
    rw [pow_one] at hX
    rw [hX]
    have hsign : (-1 : ZMod 3) ^ (3 * h * 1) = -1 := by
      rw [mul_one]
      exact h3hodd.neg_one_pow
    rw [hsign, pow_one, neg_one_mul]
  -- (3) Res(Q, X * J^3) 的尺寸与分解
  have hXJ3deg : (X * J ^ 3 : (ZMod 3)[X]).natDegree = 3 * h - 2 := by
    rw [natDegree_mul hX0 (pow_ne_zero 3 hJ0), natDegree_X, natDegree_pow, hJdeg]
    omega
  have hXJ3 : Polynomial.resultant
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) (X * J ^ 3) (3 * h) (3 * h - 2) =
      - ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff 0 *
        (Polynomial.resultant ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) J (3 * h) (h - 1)) ^ 3 := by
    have hmul := resultant_mul_right
      (f := (X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) (g₁ := X) (g₂ := J ^ 3)
      (m := 3 * h) (by rw [hQdeg])
    rw [natDegree_X, natDegree_pow, hJdeg,
      show 1 + 3 * (h - 1) = 3 * h - 2 from by omega] at hmul
    rw [hmul, hQX]
    have hpow := resultant_pow_right
      (f := (X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) (g := J) (n := 3) (m := 3 * h)
      (by rw [hQdeg]) (by rw [hJ]; norm_num)
    rw [natDegree_pow, hJdeg, show 3 * (h - 1) = 3 * h - 3 from by omega] at hpow
    rw [show 3 * (h - 1) = 3 * h - 3 from by omega, hpow]
  -- (4) Res(Q, Q')（尺寸提升一步）
  have hQQ : Polynomial.resultant
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3))
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).derivative (3 * h) (3 * h - 1) =
      - ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff 0 *
        (Polynomial.resultant ((X * J + C a) - U) J ((X * J + C a) - U).natDegree (h - 1)) ^ 9 := by
    rw [hQderiv]
    have hbump := resultant_add_right_deg
      (f := (X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) (g := X * J ^ 3)
      (m := 3 * h) (k := 1) (n := 3 * h - 2) (by rw [hXJ3deg])
    rw [show 3 * h - 2 + 1 = 3 * h - 1 from by omega] at hbump
    rw [hbump]
    have htop : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff (3 * h) = 1 := by
      rw [← hQdeg]
      exact hQmonic.coeff_natDegree
    rw [htop, one_pow, one_mul, hXJ3]
    rw [hQJ]
    ring
  -- (5) 判别式 = Q(0) Res(W,J)
  have hdegpos : 0 < ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).degree := by
    rw [← natDegree_pos_iff_degree_pos, hQdeg]
    omega
  have hrd := resultant_deriv
    (f := (X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)) hdegpos
  rw [hQdeg, hQmonic, hQQ, hN.neg_one_pow] at hrd
  rw [mul_one, neg_one_mul] at hrd
  have hdisc : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).discr =
      ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff 0 *
        (Polynomial.resultant ((X * J + C a) - U) J ((X * J + C a) - U).natDegree (h - 1)) ^ 9 := by
    linear_combination hrd
  rw [hdisc]
  have hcube := zmod3_cube_self
    (Polynomial.resultant ((X * J + C a) - U) J ((X * J + C a) - U).natDegree (h - 1))
  rw [show (9 : ℕ) = 3 * 3 from rfl, pow_mul, hcube, hcube]

/-- **第二端判别式的常数项形式**：$\operatorname{disc}(Q)=(a+1)\operatorname{Res}(H-U,J)$。 -/
theorem second_layer_discr_eval {h : ℕ} (hh : 0 < h) (hodd : Odd h)
    (hN : Odd ((3 * h) * (3 * h - 1) / 2))
    {a : ZMod 3} {J U : (ZMod 3)[X]} (hJ : J.Monic) (hJdeg : J.natDegree = h - 1)
    (hU : U.natDegree < h) (hU0 : U.eval 0 = -1) :
    ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).discr =
      (a + 1) * Polynomial.resultant ((X * J + C a) - U) J ((X * J + C a) - U).natDegree (h - 1) := by
  rw [second_layer_discr hh hodd hN hJ hJdeg hU hU0]
  have hQ0 : ((X * J + C a) ^ 3 - (X ^ 2 * J ^ 3 + U ^ 3)).coeff 0 = a + 1 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [eval_sub, eval_pow, eval_mul, eval_add, eval_X, eval_C, hU0, zero_mul, zero_add,
      zero_pow (by norm_num : 2 ≠ 0)]
    rw [zmod3_cube_self a]
    norm_num
  rw [hQ0]

end FormalDerivativeParity
