import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Vandermonde–判别式恒等式

对域 $L$、$r : \mathrm{Fin}\,n \to L$，令 $f = \prod_i (X - r_i) \in L[X]$。
本模块证明判别式的 Vandermonde 平方公式：

* `resultant_derivative_prod_linear`：
  $\operatorname{Res}(f, f') = (-1)^{n(n-1)/2} \det(\mathrm{VDM}\,r)^2$；
* `discr_prod_linear`：$\operatorname{disc}(f) = \det(\mathrm{VDM}\,r)^2$。

这是判别式奇偶接口的 (i) 步：把抽象核 `not_isSquare_of_vandermonde_cycle`
里的 $\det\mathrm{VDM}^2$ 与 $\operatorname{disc}$ 对接。

证明分三段：

1. 乘积求值：$f'(r_i) = \prod_{j \ne i} (r_i - r_j)$；
2. 无序对重排：$\prod_i \prod_{j \ne i}(r_i-r_j)
   = (-1)^{n(n-1)/2} \left(\prod_{i<j}(r_j-r_i)\right)^2$；
3. 代入 `resultant_eq_prod_eval` 与 `resultant_deriv`，并用 `Matrix.det_vandermonde`。

注意恒等式对任意 $r$ 成立（有重根时两边同为 $0$），不需要 $r$ 单射。
-/

namespace FormalDerivativeParity

open Polynomial Matrix

variable {L : Type*} [Field L]

/-- **线性因子乘积在根处的导数**：
$\left(\prod_j (X - r_j)\right)'(r_i) = \prod_{j \ne i} (r_i - r_j)$。 -/
theorem eval_derivative_prod_linear {n : ℕ} (r : Fin n → L) (i : Fin n) :
    (∏ j : Fin n, (X - C (r j) : L[X])).derivative.eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  classical
  have hsplit : (∏ j : Fin n, (X - C (r j) : L[X])) =
      (X - C (r i)) * ∏ j ∈ Finset.univ.erase i, (X - C (r j)) := by
    conv_lhs => rw [← Finset.prod_erase_mul (Finset.univ : Finset (Fin n))
      (fun j => (X - C (r j) : L[X])) (Finset.mem_univ i)]
    rw [mul_comm]
  rw [hsplit, derivative_mul]
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, one_mul]
  rw [eval_prod]
  exact Finset.prod_congr rfl fun j _ => by simp

/-- **去掉一点的乘积按两侧拆分**：
$\prod_{j \ne i}(r_i-r_j)
 = \left(\prod_{j>i}(r_i-r_j)\right)\left(\prod_{j<i}(r_i-r_j)\right)$。 -/
theorem prod_erase_eq_prod_Ioi_mul_prod_Iio {n : ℕ} (r : Fin n → L) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (r i - r j)) =
      (∏ j ∈ Finset.Ioi i, (r i - r j)) * (∏ j ∈ Finset.Iio i, (r i - r j)) := by
  classical
  have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
      Finset.mem_Iio]
    exact ⟨fun h => lt_or_gt_of_ne h.symm, fun h => h.elim ne_of_gt ne_of_lt⟩
  rw [hunion, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  exact lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)

/-- **单侧符号提取**：$\prod_{j>i}(r_i-r_j) = (-1)^{|Ioi\,i|}\prod_{j>i}(r_j-r_i)$。 -/
theorem prod_Ioi_sub_eq_neg {n : ℕ} (r : Fin n → L) (i : Fin n) :
    (∏ j ∈ Finset.Ioi i, (r i - r j)) =
      (-1) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (r j - r i) := by
  classical
  have h : ∀ j ∈ Finset.Ioi i, (r i - r j) = -(r j - r i) :=
    fun j _ => (neg_sub (r j) (r i)).symm
  rw [Finset.prod_congr rfl h, Finset.prod_neg]

/-- **无序对重排**：$\prod_i\prod_{j<i}(r_i-r_j) = \prod_i\prod_{j>i}(r_j-r_i)$。
两边是同一批无序对 $\{i,j\}$ 上的因子（大根减小根）。 -/
theorem prod_Iio_eq_prod_Ioi {n : ℕ} (r : Fin n → L) :
    (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (r i - r j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r j - r i) := by
  classical
  have hIio : ∀ i : Fin n, Finset.Iio i = Finset.univ.filter (fun j : Fin n => j < i) := by
    intro i; ext j; simp
  have hIoi : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (fun j : Fin n => i < j) := by
    intro i; ext j; simp
  calc (∏ i : Fin n, ∏ j ∈ Finset.Iio i, (r i - r j))
      = ∏ i : Fin n, ∏ j : Fin n, (if j < i then (r i - r j) else 1) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hIio i, Finset.prod_filter]
    _ = ∏ j : Fin n, ∏ i : Fin n, (if j < i then (r i - r j) else 1) := by
        rw [Finset.prod_comm]
    _ = ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, (r i - r j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [hIoi j, Finset.prod_filter]
    _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r j - r i) := rfl

/-- **无序对核心恒等式**：
$\prod_i\prod_{j\ne i}(r_i-r_j)
 = (-1)^{n(n-1)/2}\left(\prod_{i<j}(r_j-r_i)\right)^2$。 -/
theorem prod_erase_sub_eq {n : ℕ} (r : Fin n → L) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (r i - r j)) =
      (-1) ^ (n * (n - 1) / 2) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r j - r i)) ^ 2 := by
  classical
  have hsplit : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, (r i - r j)) =
        (∏ j ∈ Finset.Ioi i, (r i - r j)) * (∏ j ∈ Finset.Iio i, (r i - r j)) :=
    fun i => prod_erase_eq_prod_Ioi_mul_prod_Iio r i
  rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib]
  have hsign : (∏ i : Fin n, (-1 : L) ^ (Finset.Ioi i).card) =
      (-1 : L) ^ (n * (n - 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    simp only [Fin.card_Ioi]
    rw [Fin.sum_univ_eq_sum_range (fun m => n - 1 - m)]
    rw [Finset.sum_range_reflect (fun m => m)]
    exact Finset.sum_range_id n
  have hA : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r i - r j)) =
      (-1 : L) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r j - r i) := by
    rw [Finset.prod_congr rfl fun i _ => prod_Ioi_sub_eq_neg r i, Finset.prod_mul_distrib, hsign]
  rw [hA, prod_Iio_eq_prod_Ioi r]
  ring

/-- **线性因子乘积的根多重集**：就是各根按下标枚举得到的多重集。 -/
theorem roots_prod_linear {n : ℕ} (r : Fin n → L) :
    (∏ i : Fin n, (X - C (r i) : L[X])).roots = Finset.univ.val.map r := by
  classical
  have h : (∏ i : Fin n, (X - C (r i) : L[X])) =
      ((Finset.univ.val.map r).map (fun a => (X - C a : L[X]))).prod := by
    show (Finset.univ.val.map fun i => (X - C (r i) : L[X])).prod = _
    rw [Multiset.map_map]
    rfl
  rw [h, roots_multiset_prod_X_sub_C]

/-- **Vandermonde–判别式恒等式（resultant 形式）**：
对 $f = \prod_i (X - r_i)$（首一 $n$ 次），
$\operatorname{Res}(f, f') = (-1)^{n(n-1)/2} \det(\mathrm{VDM}\,r)^2$。 -/
theorem resultant_derivative_prod_linear {n : ℕ} (hn : 1 ≤ n) (r : Fin n → L) :
    Polynomial.resultant (∏ i : Fin n, (X - C (r i) : L[X]))
      (∏ i : Fin n, (X - C (r i) : L[X])).derivative n (n - 1) =
      (-1) ^ (n * (n - 1) / 2) * (Matrix.vandermonde r).det ^ 2 := by
  classical
  have hn' : n - 1 + 1 = n := by omega
  set f : L[X] := ∏ i : Fin n, (X - C (r i)) with hfdef
  have hfmonic : f.Monic := by
    rw [hfdef]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)
  have hfdeg : f.natDegree = n := by
    rw [hfdef, natDegree_prod_of_monic (s := Finset.univ) (f := fun i => (X - C (r i) : L[X]))
      (fun i _ => monic_X_sub_C (r i))]
    simp
  have hfsplits : f.Splits := by
    rw [hfdef, splits_prod_iff (fun i _ => X_sub_C_ne_zero (r i))]
    intro i _
    simp
  have hderiv_le : f.derivative.natDegree ≤ n - 1 := by
    have := natDegree_derivative_le f
    rwa [hfdeg] at this
  have hres := resultant_eq_prod_eval f f.derivative (n - 1) hderiv_le hfsplits
  rw [hfdeg] at hres
  have hroots : f.roots = Finset.univ.val.map r := by
    rw [hfdef]
    exact roots_prod_linear r
  have hprod : (f.roots.map f.derivative.eval).prod = ∏ i : Fin n, f.derivative.eval (r i) := by
    rw [hroots, Multiset.map_map]
    rfl
  have hderiv_eval : ∀ i : Fin n, f.derivative.eval (r i) =
      ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    intro i
    rw [hfdef]
    exact eval_derivative_prod_linear r i
  have key : Polynomial.resultant f f.derivative n (n - 1) =
      (-1) ^ (n * (n - 1) / 2) * (Matrix.vandermonde r).det ^ 2 := by
    calc Polynomial.resultant f f.derivative n (n - 1)
        = f.leadingCoeff ^ (n - 1) * (f.roots.map f.derivative.eval).prod := hres
      _ = (f.roots.map f.derivative.eval).prod := by
            rw [hfmonic.leadingCoeff, one_pow, one_mul]
      _ = ∏ i : Fin n, f.derivative.eval (r i) := hprod
      _ = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (r i - r j) :=
            Finset.prod_congr rfl fun i _ => hderiv_eval i
      _ = (-1) ^ (n * (n - 1) / 2) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (r j - r i)) ^ 2 := prod_erase_sub_eq r
      _ = (-1) ^ (n * (n - 1) / 2) * (Matrix.vandermonde r).det ^ 2 := by
            rw [Matrix.det_vandermonde]
  exact key

/-- **Vandermonde–判别式恒等式**：
$\operatorname{disc}\left(\prod_i (X-r_i)\right) = \det(\mathrm{VDM}\,r)^2$。 -/
theorem discr_prod_linear {n : ℕ} (hn : 1 ≤ n) (r : Fin n → L) :
    (∏ i : Fin n, (X - C (r i) : L[X])).discr = (Matrix.vandermonde r).det ^ 2 := by
  classical
  set f : L[X] := ∏ i : Fin n, (X - C (r i)) with hfdef
  have hfmonic : f.Monic := by
    rw [hfdef]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (r i)
  have hfdeg : f.natDegree = n := by
    rw [hfdef, natDegree_prod_of_monic (s := Finset.univ) (f := fun i => (X - C (r i) : L[X]))
      (fun i _ => monic_X_sub_C (r i))]
    simp
  have hdeg : 0 < f.degree := by
    rw [← natDegree_pos_iff_degree_pos, hfdeg]
    omega
  have hrd := resultant_deriv (f := f) hdeg
  rw [hfdeg, hfmonic.leadingCoeff, mul_one] at hrd
  have hres := resultant_derivative_prod_linear hn r
  rw [← hfdef] at hres
  rw [hres] at hrd
  have ha : ((-1 : L) ^ (n * (n - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_left_cancel₀ ha hrd).symm

end FormalDerivativeParity
