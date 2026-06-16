import FormalDerivativeRiemann.KummerMulGen

set_option maxHeartbeats 3000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的参数空间及其维数（逻辑块 S62）

第 `j` 列使用次数预算 `(t−j·d)/m+1`，与 S41–S42 完全一致。
本文件给出参数空间的有限基数 `q^{Σn_j}`，并在
`2g=(m−1)(d−1)`、`2A=m(m−1)` 与 `(m−1)d≤t` 下由 `dims_sum_M`
得到总维数 `t−g+1`。

另把 S60 的列权重条件翻译为 `degreeLT` 成员关系，供后续
乘法/Frobenius 参数映射使用。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 第 `j` 列的多项式次数空间。 -/
noncomputable abbrev KummerColumnSpace (m d t j : ℕ) :=
  Polynomial.degreeLT F ((t - j * d) / m + 1)

/-- 一般 `m` 的参数空间：`m` 个独立的低次列。 -/
abbrev ParamM (m d t : ℕ) :=
  ∀ j : Fin m, KummerColumnSpace (F := F) m d t j.val

/-- `degreeLT` 的有限性。 -/
noncomputable instance instFintypeDegreeLTOfFin (n : ℕ) :
    Fintype (Polynomial.degreeLT F n) :=
  Fintype.ofEquiv (Fin n → F) (Polynomial.degreeLTEquiv F n).toEquiv.symm

/-- `degreeLT F n` 的基数为 `q^n`。 -/
theorem card_degreeLT_of_fin (n : ℕ) :
    Fintype.card (Polynomial.degreeLT F n) = Fintype.card F ^ n := by
  have h := Fintype.card_congr (Polynomial.degreeLTEquiv F n).toEquiv
  simpa [Fintype.card_fun] using h

/-- 参数空间基数：`q^{Σ_j n_j}`。 -/
theorem card_ParamM (m d t : ℕ) :
    Fintype.card (ParamM (F := F) m d t)
      = Fintype.card F ^ ∑ j : Fin m, ((t - j.val * d) / m + 1) := by
  rw [Fintype.card_pi]
  simp_rw [card_degreeLT_of_fin]
  rw [Finset.prod_pow_eq_pow_sum]

/-- 指数和就是 S42 的 `Σ_{j<m}`。 -/
theorem sum_fin_column_budgets (m d t : ℕ) :
    ∑ j : Fin m, ((t - j.val * d) / m + 1)
      = ∑ j ∈ Finset.range m, ((t - j * d) / m + 1) := by
  exact Fin.sum_univ_eq_sum_range (fun j => (t - j * d) / m + 1) m

/-- **参数空间总基数**：在维数公式条件下为 `q^(t−g+1)`。 -/
theorem card_ParamM_eq (m d t g A : ℕ) (hm : 0 < m) (hd1 : 1 ≤ d)
    (hco : Nat.Coprime m d) (ht : (m - 1) * d ≤ t)
    (hg : 2 * g = (m - 1) * (d - 1)) (hA : 2 * A = m * (m - 1)) :
    Fintype.card (ParamM (F := F) m d t) = Fintype.card F ^ (t - g + 1) := by
  rw [card_ParamM, sum_fin_column_budgets, dims_sum_M hm hd1 hco ht hg hA]

/-- 列权重 `j·d+m·deg A≤t` 给出对应的 `degreeLT` 成员。 -/
theorem mem_columnSpace_of_weight {m d t j : ℕ} (hm : 0 < m) (hjd : j * d ≤ t) {A : F[X]}
    (hweight : kummerWeight d m j A ≤ t) :
    A ∈ KummerColumnSpace (F := F) m d t j := by
  rw [Polynomial.mem_degreeLT]
  by_cases hA : A = 0
  · rw [hA, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · apply (Polynomial.natDegree_lt_iff_degree_lt hA).mp
    unfold kummerWeight at hweight
    have hdeg : m * A.natDegree ≤ t - j * d := by
      exact Nat.le_sub_of_add_le' hweight
    have hle : A.natDegree ≤ (t - j * d) / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hdeg)
    omega

/-- 参数空间到 `m` 分量函数的转换。 -/
noncomputable def cfuncMOfParam {m d t : ℕ} (D : F[X]) (b : ParamM (F := F) m d t) : CFuncM m D where
  A j := (b j : F[X])

/-- 参数各列的权重不超过 `t`（在 `j*d≤t` 的有效范围内）。 -/
theorem kummerWeight_cfuncMOfParam_le {m d t : ℕ} (hm : 0 < m) {j : ℕ}
    (hjd : j * d ≤ t) (b : ParamM (F := F) m d t) (hj : j < m) :
    kummerWeight d m j ((b ⟨j, hj⟩ : F[X])) ≤ t := by
  have hmem := Polynomial.mem_degreeLT.mp (b ⟨j, hj⟩).2
  by_cases hA : (b ⟨j, hj⟩ : F[X]) = 0
  · unfold kummerWeight
    rw [hA, Polynomial.natDegree_zero, mul_zero, add_zero]
    exact hjd
  · have hdeg : (b ⟨j, hj⟩ : F[X]).natDegree < (t - j * d) / m + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hA).mpr hmem
    unfold kummerWeight
    have hdiv := Nat.div_mul_le_self (t - j * d) m
    have hsub : j * d + (t - j * d) = t := Nat.add_sub_of_le hjd
    have hdeg' : (b ⟨j, hj⟩ : F[X]).natDegree ≤ (t - j * d) / m := by omega
    have hle : m * (b ⟨j, hj⟩ : F[X]).natDegree ≤ m * ((t - j * d) / m) :=
      Nat.mul_le_mul_left m hdeg'
    calc
      j * d + m * (b ⟨j, hj⟩ : F[X]).natDegree
          ≤ j * d + m * ((t - j * d) / m) := Nat.add_le_add_left hle _
      _ ≤ j * d + (t - j * d) := by
        apply Nat.add_le_add_left _ _
        simpa [Nat.mul_comm] using hdiv
      _ = t := hsub

/-- **卷积乘法保持参数预算**：`u∈ParamM t`、`v∈ParamM s` 时，
乘积各列可放入 `ParamM (t+s)`（需 `r*d≤t+s`）。 -/
theorem mem_param_mulMColumn {m d t s : ℕ} (hm : 0 < m) {D : F[X]} (hD : D.natDegree ≤ d)
    (u v : Fin m → F[X]) (hu : ∀ i : Fin m, kummerWeight d m i.val (u i) ≤ t)
    (hv : ∀ j : Fin m, kummerWeight d m j.val (v j) ≤ s)
    {r : Fin m} (hrd : r.val * d ≤ t + s) :
    mulMColumn m D u v r ∈ KummerColumnSpace (F := F) m d (t + s) r.val := by
  apply mem_columnSpace_of_weight hm hrd
  exact kummerWeight_mulMColumn_le hD u v hu hv r

end Kummer
end FormalDerivativeRiemann
