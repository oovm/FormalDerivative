import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Tactic

/-!
# 独立性与尺寸：A/B/C 的有限模型

本文件只对照 02 §2 的三组外部输入，不重证其解析结论：

* A（短形式与指数控制）：以“整数矩阵的坐标有界”为有限模型，证明
  `|det A| ≤ r! B^r`。这只是 Leibniz 展开的粗界，不是
  `span_short_integralRamified_eq_top` 或 `indexLe_normalizedPoincare`。
* B（第二矩与独立性）：Gram 矩阵 `gram ℝ v` 的行列式非零等价于 `v` 线性无关。
  这是可复用的线性代数判据；解析第二矩估计 `enough_forms` 仍属外部输入。
* C（整格长度下界）：非零整数向量的坐标平方和至少为 `1`，非零整数行列式的
  绝对值至少为 `1`。分母不受控时有理向量只能得到 `1/q` 的下界，因此整性格
  必须另行控制分母。

合并只做到粗模型：短整数矩阵若有非零行列式，则 `1 ≤ r! B^r`，从而 `B ≠ 0`。
这与原证明所需的解析参数范围相差很远，故本文件不连接素数加权和减主项后的余量。
-/

namespace FormalDerivativeRiemann

open Matrix

/-! ## A：短形式的行列式上界 -/

/-- 坐标有界的整数矩阵，行列式绝对值受 `r! * B^r` 控制。 -/
theorem abs_det_le_factorial_mul_pow {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) {B : ℕ}
    (h : ∀ i j, |A i j| ≤ (B : ℤ)) :
    |A.det| ≤ (Nat.factorial r : ℤ) * (B : ℤ) ^ r := by
  have hdet :=
    Matrix.det_le (A := A) (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ))
      (x := (B : ℤ)) h
  simpa [Fintype.card_fin, nsmul_eq_mul] using hdet

/-! ## B：第二矩与独立性 -/

/-- Gram 矩阵的行列式非零给出线性无关，作为第二矩独立性的模型判据。 -/
theorem linearIndependent_of_gram_det_ne_zero {r n : ℕ}
    {v : Fin n → EuclideanSpace ℝ (Fin r)}
    (h : (Matrix.gram ℝ v).det ≠ 0) : LinearIndependent ℝ v :=
  Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ) h

/-- 失败对照：全零族没有独立的第二矩。 -/
theorem zero_family_not_linearIndependent :
    ¬ LinearIndependent ℝ (fun _ : Fin 2 => (0 : EuclideanSpace ℝ (Fin 2))) := by
  intro h
  exact (h.ne_zero 0) rfl

/-- 失败对照：重复向量给出相关族，Gram 行列式为零。 -/
theorem repeated_pair_not_linearIndependent (v : EuclideanSpace ℝ (Fin 2)) :
    ¬ LinearIndependent ℝ ![v, v] := by
  rw [LinearIndependent.pair_iff]
  intro h
  have h1 := (h 1 (-1) (by simp)).1
  exact one_ne_zero h1

/-! ## C：整格长度下界与分母 -/

/-- 整数向量的长度平方（按重数计数）：各坐标 `natAbs` 的平方和。 -/
def intNormSq {r : ℕ} (v : Fin r → ℤ) : ℕ :=
  ∑ i, (v i).natAbs ^ 2

/-- 非零整数向量的长度平方至少为 `1`。 -/
theorem one_le_intNormSq_of_ne_zero {r : ℕ} {v : Fin r → ℤ} (hv : v ≠ 0) :
    1 ≤ intNormSq v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    have h' : ∀ i, v i = 0 := by
      intro i
      by_contra hi
      exact h ⟨i, hi⟩
    exact hv (funext h')
  have h1 : 1 ≤ (v i).natAbs := Int.natAbs_pos.mpr hi
  have h2 : 1 ≤ (v i).natAbs ^ 2 := by nlinarith
  have h3 : (v i).natAbs ^ 2 ≤ intNormSq v := by
    unfold intNormSq
    exact Finset.single_le_sum (f := fun j => (v j).natAbs ^ 2)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  exact le_trans h2 h3

/-- 坐标上界控制长度平方：`∑ v_i^2 ≤ r B^2`。 -/
theorem intNormSq_le {r : ℕ} {v : Fin r → ℤ} {B : ℕ}
    (h : ∀ i, (v i).natAbs ≤ B) : intNormSq v ≤ r * B ^ 2 := by
  unfold intNormSq
  calc
    ∑ i, (v i).natAbs ^ 2 ≤ ∑ _i : Fin r, B ^ 2 := by
      exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (h i) 2
    _ = r * B ^ 2 := by simp [Finset.card_univ]

/-- 非零整数行列式的绝对值至少为 `1`。 -/
theorem one_le_abs_det_of_ne_zero {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (h : A.det ≠ 0) : (1 : ℤ) ≤ |A.det| :=
  Int.one_le_abs h

/-- 分母 `q` 越大，非零有理数的长度下界 `1/q` 越小；整性格必须控制分母。 -/
theorem rat_denominator_lower_bound {a : ℤ} {q : ℕ} (ha : a ≠ 0) (hq : 0 < q) :
    (1 : ℝ) / q ≤ |(a : ℝ) / q| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs ha
  rw [abs_div, abs_of_pos hqR]
  exact div_le_div_of_nonneg_right h1 (le_of_lt hqR)

/-- 失败对照：不存在对所有非零有理数一致的正下界；分母增大时 `1/q` 趋于零。 -/
theorem no_uniform_rat_lower_bound :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ (a : ℤ), a ≠ 0 → ∀ q : ℕ, 0 < q → ε ≤ |(a : ℝ) / q| := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hε
  have hq : 0 < n + 1 := Nat.succ_pos n
  have hle := h 1 (by norm_num) (n + 1) hq
  push_cast at hle
  have heq : |(1 : ℝ) / ((n : ℝ) + 1)| = 1 / ((n : ℝ) + 1) := by
    rw [abs_div, abs_one, abs_of_pos (by positivity)]
  rw [heq] at hle
  linarith

/-! ## 粗合并：A + C -/

/-- 短整数矩阵与非零行列式合并：`1 ≤ r! B^r`。 -/
theorem one_le_factorial_mul_pow_of_det_ne_zero {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℤ) {B : ℕ}
    (hshort : ∀ i j, |A i j| ≤ (B : ℤ)) (hdet : A.det ≠ 0) :
    (1 : ℤ) ≤ (Nat.factorial r : ℤ) * (B : ℤ) ^ r :=
  le_trans (one_le_abs_det_of_ne_zero A hdet)
    (abs_det_le_factorial_mul_pow A hshort)

/-- 粗合并的推论：非零短整数行列式迫使高度上界不为零。 -/
theorem bound_ne_zero_of_det_ne_zero {r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin r) (Fin r) ℤ) {B : ℕ}
    (hshort : ∀ i j, |A i j| ≤ (B : ℤ)) (hdet : A.det ≠ 0) : B ≠ 0 := by
  intro hB
  have h := one_le_factorial_mul_pow_of_det_ne_zero A hshort hdet
  rw [hB] at h
  simp [Nat.pos_iff_ne_zero.mp hr] at h

/-- 单个非零整数向量在坐标上界下的粗高度下界：`1 ≤ r B^2`。 -/
theorem one_le_rank_mul_bound_sq {r : ℕ} {v : Fin r → ℤ} {B : ℕ}
    (hv : v ≠ 0) (hshort : ∀ i, (v i).natAbs ≤ B) : 1 ≤ r * B ^ 2 :=
  le_trans (one_le_intNormSq_of_ne_zero hv) (intNormSq_le hshort)

end FormalDerivativeRiemann
