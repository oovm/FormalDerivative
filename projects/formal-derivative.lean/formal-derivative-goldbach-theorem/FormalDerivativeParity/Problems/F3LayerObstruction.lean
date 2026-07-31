import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import FormalDerivativeParity.Problems.F3TargetLayer

/-!
# §7.3 单项式层的判别式障碍（代数骨架）

对 $h=3^j$（$j\ge2$ 偶）、$H=T^h-T+1$、初选层 $A=T^{3h-1}$，纸面上的换层证据是：
若两端都不可约，则共享参数同余给出 $P(0)=-1$；而 $P'=-T^{3h-2}$ 不随 $U$ 改变，
于是 $\operatorname{disc}P=1$。次数 $m=3h-1\equiv2\pmod4$ 为偶，偶次不可约多项式的
判别式在 $\mathbb F_3$ 中必为非平方（Frobenius 偶长单循环给出 Vandermonde 变号），
矛盾。

本模块交付可机器检验的代数骨架：

* `resultant_derivative_monomial`：首一、次数 $m$、$P'=-T^{m-1}$、$P(0)=-1$、
  $m$ 偶 $\Rightarrow$ $\operatorname{Res}(P,P')=-1$；
* `discr_eq_one_of_derivative_monomial`：同一假设下 $\operatorname{disc}P=1$；
* `DiscrParityInterface`：把尚未形式化的 Frobenius–Vandermonde 链接显式列为接口
  （偶次首一不可约 $\Rightarrow$ 判别式非平方）；
* `no_irreducible_of_derivative_monomial`：在接口下，这样的 $P$ 不可约必假。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- **单项式层的 resultant**：首一 $P$ 次数 $m$ 偶、$P'=-T^{m-1}$、$P(0)=-1$ 时
$\operatorname{Res}(P,P')=-1$。 -/
theorem resultant_derivative_monomial {m : ℕ} (hm : 0 < m) (hme : Even m)
    {P : (ZMod 3)[X]} (_hP : P.Monic) (hdeg : P.natDegree = m)
    (hder : P.derivative = - X ^ (m - 1)) (h0 : P.coeff 0 = -1) :
    Polynomial.resultant P P.derivative m (m - 1) = -1 := by
  have hmdeg : P.natDegree ≤ m := by rw [hdeg]
  rw [hder, neg_eq_neg_one_mul]
  rw [show (-1 : (ZMod 3)[X]) = C (-1) from by simp]
  rw [resultant_C_mul_right]
  rw [resultant_X_pow_right (f := P) (m := m) (n := m - 1) hmdeg, h0]
  have hm1 : (-1 : ZMod 3) ^ m = 1 := hme.neg_one_pow
  have hm2 : (-1 : ZMod 3) ^ (m * (m - 1)) = 1 := (hme.mul_right (m - 1)).neg_one_pow
  have hm3 : (-1 : ZMod 3) ^ (m - 1) = -1 :=
    (Nat.Even.sub_odd (by omega) hme odd_one).neg_one_pow
  rw [hm1, hm2, hm3]
  ring

/-- **单项式层的判别式**：同一假设下 $\operatorname{disc}P=1$（需 $m(m-1)/2$ 为奇数，
即 $m\equiv2\pmod4$）。 -/
theorem discr_eq_one_of_derivative_monomial {m : ℕ} (hm : 0 < m) (hme : Even m)
    (hodd : Odd (m * (m - 1) / 2))
    {P : (ZMod 3)[X]} (hP : P.Monic) (hdeg : P.natDegree = m)
    (hder : P.derivative = - X ^ (m - 1)) (h0 : P.coeff 0 = -1) :
    P.discr = 1 := by
  have hdegpos : 0 < P.degree := by
    rw [← natDegree_pos_iff_degree_pos]
    omega
  have hres := resultant_derivative_monomial hm hme hP hdeg hder h0
  have hrd := resultant_deriv (f := P) hdegpos
  rw [hdeg, hP, hres, hodd.neg_one_pow] at hrd
  rw [mul_one, neg_one_mul] at hrd
  linear_combination hrd

/-- **判别式奇偶接口**（§7.3 待补的 Frobenius–Vandermonde 链接）：
奇特征域上，偶次首一不可约多项式的判别式非平方。

证明思路（纸面）：Frobenius 在 $m$ 个根上是偶长单循环，符号为 $-1$，
故 Vandermonde 乘积变号而不在底域；若判别式是平方，Vandermonde 只能取 $\pm$ 平方根，
落在底域，矛盾。 -/
def DiscrParityInterface : Prop :=
  ∀ (P : (ZMod 3)[X]), P.Monic → Irreducible P → Even P.natDegree → ¬ IsSquare P.discr

/-- **判别式接口的二次切片**：首项非零的二次式若不可约，则其判别式非平方。
这是接口在最小偶次数上的无条件实例；一般次数的 Frobenius–Vandermonde 链接仍待补。 -/
theorem irreducible_quadratic_discrim_not_sq {a b c : ZMod 3} (ha : a ≠ 0)
    (hirr : Irreducible (C a * X ^ 2 + C b * X + C c)) :
    ∀ s : ZMod 3, discrim a b c ≠ s ^ 2 := by
  haveI : NeZero (2 : ZMod 3) := ⟨by decide⟩
  intro s hs
  have hsq : discrim a b c = s * s := by rw [hs, sq]
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero (K := ZMod 3) ha ⟨s, hsq⟩
  have hP : (C a * X ^ 2 + C b * X + C c).eval x = 0 := by
    simpa [eval_add, eval_mul, eval_pow, pow_two, mul_assoc] using hx
  have hdvd : (X - C x) ∣ (C a * X ^ 2 + C b * X + C c) :=
    (dvd_iff_isRoot).mpr hP
  have hdegP : (C a * X ^ 2 + C b * X + C c).natDegree = 2 := by
    compute_degree!
  have hxunit : ¬ IsUnit (X - C x : (ZMod 3)[X]) := by
    intro hu
    have hdeg := (isUnit_iff_degree_eq_zero (R := ZMod 3)).mp hu
    rw [degree_X_sub_C] at hdeg
    exact one_ne_zero hdeg
  obtain ⟨Q, hQ⟩ := hdvd
  have hQunit : IsUnit Q := (hirr.isUnit_or_isUnit hQ).resolve_left hxunit
  have hQdeg : Q.natDegree = 0 := by
    have hd := (isUnit_iff_degree_eq_zero (R := ZMod 3)).mp hQunit
    exact natDegree_eq_of_degree_eq_some hd
  have hdeg1 : (C a * X ^ 2 + C b * X + C c).natDegree = 1 := by
    rw [hQ, natDegree_mul (X_sub_C_ne_zero x) (IsUnit.ne_zero hQunit),
      natDegree_X_sub_C, hQdeg]
  omega

/-- 二次切片（可约方向）：首项非零、判别式为平方 $\Rightarrow$ 二次式可约。 -/
theorem not_irreducible_quadratic_of_discrim_eq_sq {a b c : ZMod 3} (ha : a ≠ 0)
    {s : ZMod 3} (hs : discrim a b c = s ^ 2) :
    ¬ Irreducible (C a * X ^ 2 + C b * X + C c) := by
  intro hirr
  exact irreducible_quadratic_discrim_not_sq ha hirr s hs

/-- 二次式的 `Polynomial.discr` 等于 `discrim`（首一情形）。 -/
theorem discr_quadratic_eq {b c : ZMod 3} :
    (X ^ 2 + C b * X + C c).discr = discrim 1 b c := by
  rw [discr_of_degree_eq_two (f := X ^ 2 + C b * X + C c) (by compute_degree!)]
  simp [discrim]

/-- **接口的二次实例（精确形式）**：首一二次式不可约 $\Rightarrow$ 判别式非平方。 -/
theorem irreducible_monic_quadratic_discr_not_square {b c : ZMod 3}
    (hirr : Irreducible (X ^ 2 + C b * X + C c)) :
    ¬ IsSquare (X ^ 2 + C b * X + C c).discr := by
  intro hs
  obtain ⟨s, hs'⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [discr_quadratic_eq] at hs'
  have hirr' : Irreducible (C (1 : ZMod 3) * X ^ 2 + C b * X + C c) := by
    simpa using hirr
  exact irreducible_quadratic_discrim_not_sq (a := 1) (b := b) (c := c)
    one_ne_zero hirr' s hs'

/-- **判别式接口在次数 $2$ 上的完整实例**：与 `DiscrParityInterface` 的陈述一致。 -/
theorem discr_parity_degree_two (P : (ZMod 3)[X]) (hmon : P.Monic)
    (hirr : Irreducible P) (hdeg : P.natDegree = 2) :
    ¬ IsSquare P.discr := by
  have hP : P = X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) :=
    monic_deg_two_eq hmon hdeg
  rw [hP] at hirr ⊢
  exact irreducible_monic_quadratic_discr_not_square hirr

/-- **单端障碍（接口下）**：首一偶次 $m$、$P'=-T^{m-1}$、$P(0)=-1$、
$m(m-1)/2$ 奇 $\Rightarrow$ $P$ 不可能不可约。 -/
theorem no_irreducible_of_derivative_monomial (hpar : DiscrParityInterface)
    {m : ℕ} (hm : 0 < m) (hme : Even m) (hodd : Odd (m * (m - 1) / 2))
    {P : (ZMod 3)[X]} (hP : P.Monic) (hdeg : P.natDegree = m)
    (hder : P.derivative = - X ^ (m - 1)) (h0 : P.coeff 0 = -1) :
    ¬ Irreducible P := by
  intro hirr
  have hdisc : P.discr = 1 :=
    discr_eq_one_of_derivative_monomial hm hme hodd hP hdeg hder h0
  exact hpar P hP hirr (by rw [hdeg]; exact hme) (by rw [hdisc]; exact ⟨1, by ring⟩)

/-! ## 应用到单项式层 -/

/-- 共享参数同余在整个底域上取零。 -/
theorem eval_eq_zero_of_dvd_X_pow_three_sub_X {S : (ZMod 3)[X]}
    (h : (X ^ 3 - X) ∣ S) (x : ZMod 3) : S.eval x = 0 := by
  obtain ⟨r, hr⟩ := h
  rw [hr]
  simp only [eval_mul, eval_sub, eval_X, eval_pow, zmod3_cube_self, sub_self, zero_mul]

/-- **单项式层单端障碍**：$P=T^{3h-1}+U^3$、$\deg U<h$、$U(0)=-1$ 时，
在判别式奇偶接口下 $P$ 不可能不可约。 -/
theorem monomial_layer_obstruction (hpar : DiscrParityInterface)
    {h : ℕ} (hh : 0 < h) (hme : Even (3 * h - 1))
    (hodd : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {U : (ZMod 3)[X]} (hU : U.natDegree < h) (hU0 : U.eval 0 = -1) :
    ¬ Irreducible (X ^ (3 * h - 1) + U ^ 3) := by
  have hm : 0 < 3 * h - 1 := by omega
  have hU3 : (U ^ 3).natDegree < 3 * h - 1 := by
    rcases eq_or_ne U 0 with rfl | hUne
    · simp [hm]
    · rw [natDegree_pow]
      have h1 : U.natDegree ≤ h - 1 := by omega
      have h2 : 3 * U.natDegree ≤ 3 * (h - 1) := by omega
      omega
  have hmonic : (X ^ (3 * h - 1) + U ^ 3).Monic := by
    rcases eq_or_ne (U ^ 3) 0 with h0 | h0
    · rw [h0, add_zero]
      exact monic_X_pow (3 * h - 1)
    · refine monic_X_pow_add ?_
      exact (natDegree_lt_iff_degree_lt h0).mp hU3
  have hdeg : (X ^ (3 * h - 1) + U ^ 3).natDegree = 3 * h - 1 := by
    have hU3' : (U ^ 3).natDegree < (X ^ (3 * h - 1) : (ZMod 3)[X]).natDegree := by
      rw [natDegree_X_pow]
      exact hU3
    rw [natDegree_add_eq_left_of_natDegree_lt hU3', natDegree_X_pow]
  have hP0 : (X ^ (3 * h - 1) + U ^ 3).eval 0 = -1 := by
    simp only [eval_add, eval_pow, eval_X]
    rw [zero_pow (by omega), hU0]
    ring
  have hcoeff : (X ^ (3 * h - 1) + U ^ 3).coeff 0 = -1 := by
    rw [coeff_zero_eq_eval_zero]
    exact hP0
  have hder : (X ^ (3 * h - 1) + U ^ 3).derivative = - X ^ (3 * h - 1 - 1) := by
    rw [show 3 * h - 1 - 1 = 3 * h - 2 from by omega]
    exact monomial_layer_derivative hh U
  exact no_irreducible_of_derivative_monomial hpar hm hme hodd hmonic hdeg hder hcoeff

/-- **单项式层双端障碍**：$h$ 奇、$H=T^h-T+1$、$A=T^{3h-1}$ 时，在判别式奇偶接口下
不存在扰动 $U$（$\deg U<h$）使两端同时不可约。 -/
theorem monomial_layer_no_pair (hpar : DiscrParityInterface)
    {h : ℕ} (hh : 0 < h) (hoddh : Odd h)
    (hme : Even (3 * h - 1))
    (hodd : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {U : (ZMod 3)[X]} (hU : U.natDegree < h)
    (hP : Irreducible (X ^ (3 * h - 1) + U ^ 3))
    (hPd : 1 < (X ^ (3 * h - 1) + U ^ 3).natDegree)
    (hQ : Irreducible ((X ^ h - X + 1) ^ 3 - (X ^ (3 * h - 1) + U ^ 3)))
    (hQd : 1 < ((X ^ h - X + 1) ^ 3 - (X ^ (3 * h - 1) + U ^ 3)).natDegree) :
    False := by
  have hH0 : (X ^ h - X + 1 : (ZMod 3)[X]).eval 0 = 1 := by
    rw [eval_add, eval_sub, eval_pow, eval_X, eval_one, zero_pow hh.ne']
    ring
  have hH1 : (X ^ h - X + 1 : (ZMod 3)[X]).eval 1 = 1 := by
    rw [eval_add, eval_sub, eval_pow, eval_X, eval_one, one_pow]
    ring
  have hHm : (X ^ h - X + 1 : (ZMod 3)[X]).eval (-1) = 1 := by
    rw [eval_add, eval_sub, eval_pow, eval_X, eval_one, hoddh.neg_one_pow]
    ring
  have hcong := shared_param_congruence (H := X ^ h - X + 1) (A := X ^ (3 * h - 1))
    (U := U) hP hPd hQ hQd (by rw [hH0]; decide) (by rw [hH1]; decide)
    (by rw [hHm]; decide)
  have hS0 : (U + X ^ (3 * h - 1) + (X ^ h - X + 1)).eval 0 = 0 :=
    eval_eq_zero_of_dvd_X_pow_three_sub_X hcong 0
  have hU0 : U.eval 0 = -1 := by
    have hv := hS0
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one] at hv
    rw [zero_pow (show 3 * h - 1 ≠ 0 by omega), zero_pow hh.ne'] at hv
    rw [sub_self, zero_add, add_zero] at hv
    linear_combination hv
  exact monomial_layer_obstruction hpar hh hme hodd hU hU0 hP

/-! ## $h=9^t$ 的算术实例化 -/

/-- $9^t=4s+1$（对 $t$ 归纳）。 -/
theorem nine_pow_eq_four_mul_add_one (t : ℕ) : ∃ s : ℕ, 9 ^ t = 4 * s + 1 := by
  induction t with
  | zero => exact ⟨0, by norm_num⟩
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨9 * s + 2, by rw [pow_succ, hs]; ring⟩

/-- $9^t$ 为奇数。 -/
theorem odd_nine_pow (t : ℕ) : Odd (9 ^ t) := by
  have h9 : Odd 9 := ⟨4, by norm_num⟩
  exact h9.pow

/-- $h=9^t$ 满足单项式层障碍的三条奇偶前提：$h$ 奇、$3h-1$ 偶、
$(3h-1)(3h-2)/2$ 奇。 -/
theorem parity_nine_pow (t : ℕ) :
    Odd (9 ^ t) ∧ Even (3 * 9 ^ t - 1) ∧
      Odd ((3 * 9 ^ t - 1) * ((3 * 9 ^ t - 1) - 1) / 2) := by
  obtain ⟨s, hs⟩ := nine_pow_eq_four_mul_add_one t
  have hodd : Odd (9 ^ t) := odd_nine_pow t
  have hthree : Odd (3 * 9 ^ t) := by
    have h : Odd (9 ^ t * 3) := hodd.mul (show Odd 3 from ⟨1, by norm_num⟩)
    simpa [mul_comm] using h
  have heven : Even (3 * 9 ^ t - 1) := Nat.Odd.sub_odd hthree odd_one
  have hmain : Odd ((3 * 9 ^ t - 1) * ((3 * 9 ^ t - 1) - 1) / 2) := by
    have hm : 3 * 9 ^ t - 1 = 12 * s + 2 := by rw [hs]; omega
    rw [hm]
    have hm2 : 12 * s + 2 - 1 = 12 * s + 1 := by omega
    rw [hm2]
    rw [show (12 * s + 2) * (12 * s + 1) / 2 = (6 * s + 1) * (12 * s + 1) from by
      have h : 12 * s + 2 = 2 * (6 * s + 1) := by ring
      rw [h, Nat.mul_assoc]
      exact Nat.mul_div_right _ (by norm_num)]
    exact (show Odd (6 * s + 1) from ⟨3 * s, by ring⟩).mul
      (show Odd (12 * s + 1) from ⟨6 * s, by ring⟩)
  exact ⟨hodd, heven, hmain⟩

/-- **$h=9^t$ 的单项式层双端障碍**：在判别式奇偶接口下，目标族
$H=T^{9^t}-T+1$、初选层 $A=T^{3\cdot9^t-1}$ 中不存在扰动使两端同时不可约。 -/
theorem no_pair_on_nine_pow (hpar : DiscrParityInterface) (t : ℕ)
    {U : (ZMod 3)[X]} (hU : U.natDegree < 9 ^ t)
    (hP : Irreducible (X ^ (3 * 9 ^ t - 1) + U ^ 3))
    (hPd : 1 < (X ^ (3 * 9 ^ t - 1) + U ^ 3).natDegree)
    (hQ : Irreducible ((X ^ (9 ^ t) - X + 1) ^ 3 - (X ^ (3 * 9 ^ t - 1) + U ^ 3)))
    (hQd : 1 < ((X ^ (9 ^ t) - X + 1) ^ 3 - (X ^ (3 * 9 ^ t - 1) + U ^ 3)).natDegree) :
    False := by
  obtain ⟨hodd, heven, hodd2⟩ := parity_nine_pow t
  exact monomial_layer_no_pair hpar (by positivity) hodd heven hodd2 hU hP hPd hQ hQd

end FormalDerivativeParity
