import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import FormalDerivativeParity.Problems.F3TargetDisc
import FormalDerivativeParity.Problems.F3DiscrInterface

/-!
# 目标层的判别式必要条件：$\operatorname{Res}(U,J)=2$

判别式奇偶接口（`F3DiscrInterface`）现在无条件成立，因此目标层
$P=T^2J^3+U^3$ 的不可约性给出一个纯代数必要条件：

$$\operatorname{disc}P=\operatorname{Res}(U,J)\ \text{非平方}\iff \operatorname{Res}(U,J)=2
\quad(\mathbb F_3).$$

本模块把这一必要条件下沉为定理 `target_layer_resultant_eq_two_of_irreducible`：
在 $h$ 奇、$m=3h-1\equiv2\pmod4$、$J$ 首一 $\deg J=h-1$、$\deg U<h$、$U(0)=-1$ 时，
若 $P$ 不可约，则 $\operatorname{Res}(U,J)=2$。这是下一轮寻找无界族 $V$ 的搜索剪枝规则。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- **$\mathbb F_3$ 中非平方元必为 $2$**（$0=0^2$、$1=1^2$）。 -/
theorem zmod3_eq_two_of_not_isSquare {x : ZMod 3} (hx : ¬ IsSquare x) : x = 2 := by
  revert x
  decide

/-- 目标层 $P=T^2J^3+U^3$ 的首一性与次数（与 `target_layer_discr` 的假设一致）。 -/
theorem target_layer_monic_and_degree {h : ℕ} (hh : 0 < h)
    {J U : (ZMod 3)[X]} (hJ : J.Monic) (hJdeg : J.natDegree = h - 1)
    (hU : U.natDegree < h) (hU0 : U.eval 0 = -1) :
    (X ^ 2 * J ^ 3 + U ^ 3).Monic ∧ (X ^ 2 * J ^ 3 + U ^ 3).natDegree = 3 * h - 1 := by
  have hJ0 : J ≠ 0 := hJ.ne_zero
  have hU0' : U ≠ 0 := by
    intro hzero
    rw [hzero] at hU0
    simp at hU0
  have hX0 : (X : (ZMod 3)[X]) ≠ 0 := X_ne_zero
  have hJ3deg : (J ^ 3 : (ZMod 3)[X]).natDegree = 3 * (h - 1) := by
    rw [natDegree_pow, hJdeg]
  have hX2J3deg : (X ^ 2 * J ^ 3 : (ZMod 3)[X]).natDegree = 3 * h - 1 := by
    rw [natDegree_mul (pow_ne_zero 2 hX0) (pow_ne_zero 3 hJ0),
      natDegree_X_pow, hJ3deg]
    omega
  have hU3deg : (U ^ 3 : (ZMod 3)[X]).natDegree = 3 * U.natDegree := by
    rw [natDegree_pow]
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
    rw [natDegree_add_eq_left_of_natDegree_lt hnat_lt, hX2J3deg]
  exact ⟨hmonic, hdeg⟩

/-- **目标层的搜索剪枝规则**：在判别式奇偶接口下，$P=T^2J^3+U^3$ 不可约迫使
$\operatorname{Res}(U,J)=2$（$\mathbb F_3$ 中唯一非平方元）。 -/
theorem target_layer_resultant_eq_two_of_irreducible {h : ℕ} (hh : 0 < h) (hodd : Odd h)
    (hme : Even (3 * h - 1))
    (hoddm : Odd ((3 * h - 1) * ((3 * h - 1) - 1) / 2))
    {J U : (ZMod 3)[X]} (hJ : J.Monic) (hJdeg : J.natDegree = h - 1)
    (hU : U.natDegree < h) (hU0 : U.eval 0 = -1)
    (hirr : Irreducible (X ^ 2 * J ^ 3 + U ^ 3)) :
    Polynomial.resultant U J U.natDegree (h - 1) = 2 := by
  obtain ⟨hmon, hdeg⟩ := target_layer_monic_and_degree hh hJ hJdeg hU hU0
  have hdisc := target_layer_discr hh hodd hme hoddm hJ hJdeg hU hU0
  have hns : ¬ IsSquare (X ^ 2 * J ^ 3 + U ^ 3).discr :=
    not_isSquare_discr_of_irreducible hirr hmon (by rw [hdeg]; exact hme) (by decide)
  rw [hdisc] at hns
  exact zmod3_eq_two_of_not_isSquare hns

end FormalDerivativeParity
