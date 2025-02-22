import FormalDerivativeParity.Problems.MonicDegreeFintype
import FormalDerivativeParity.Problems.PolynomialGoldbachLocal

/-!
# 从加权计数到二元哥德巴赫表示

把 `MonicDegreeFintype` 的计数链接到 `PolynomialGoldbachLocal` 的命题上：

- `hasGoldbachAtDegree_of_polyRepCount_pos`：计数 `R_m(F) > 0` 就是表示存在；
- `hasGoldbachAtDegree_of_weighted_gt`：加权和超过误差界 `2n³3^{n/2}` 即得表示；
- `fixedFieldGoldbach_of_weighted_bound`：逐目标加权下界足以推出 `F₃[T]` 的
  固定域哥德巴赫命题 `FixedFieldGoldbach`。

于是整条推理只剩一个未证的输入：对所有充分高次首一 `F`，
`W_{n-1}(F) > 2n³3^{n/2}`。蓝图 §4 把这项逐目标正性记为开放问题。
-/

namespace FormalDerivativeParity

open Polynomial

/-- 计数为正即给出一个 `(m, n)` 表示。 -/
theorem hasGoldbachAtDegree_of_polyRepCount_pos {F : (ZMod 3)[X]} (hF : F.Monic)
    {m n : ℕ} (hFn : F.natDegree = n) (hmn : m < n) (h : 0 < polyRepCount F m) :
    HasGoldbachAtDegree F m := by
  classical
  unfold polyRepCount at h
  rw [Finset.card_pos] at h
  obtain ⟨P, hP⟩ := h
  rw [Finset.mem_filter] at hP
  obtain ⟨-, hirr, hcom⟩ := hP
  refine ⟨by omega, P.1, P.2.1, P.2.2, hirr, ?_, ?_, hcom⟩
  · exact hF.sub_of_left (by
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree P.2.1.ne_zero, hFn, P.2.2]
      exact_mod_cast hmn)
  · rw [natDegree_sub_complement hFn P.2.2 hmn, hFn]

/-- 加权和超过误差界即给出一个表示。 -/
theorem hasGoldbachAtDegree_of_weighted_gt {F : (ZMod 3)[X]} {n : ℕ}
    (hF : F.Monic) (hFn : F.natDegree = n) (hn : 2 ≤ n)
    (hW : 2 * (n ^ 3 * 3 ^ (n / 2)) < polyWeightedCount F (n - 1)) :
    HasGoldbachAtDegree F (n - 1) :=
  hasGoldbachAtDegree_of_polyRepCount_pos hF hFn (by omega)
    (polyRepCount_pos_of_weighted hF hFn hn hW)

/-- 逐目标加权下界足以推出 `F₃[T]` 的固定域哥德巴赫命题。 -/
theorem fixedFieldGoldbach_of_weighted_bound
    (h : ∃ N : ℕ, ∀ F : (ZMod 3)[X], F.Monic → N ≤ F.natDegree →
      2 * (F.natDegree ^ 3 * 3 ^ (F.natDegree / 2)) <
        polyWeightedCount F (F.natDegree - 1)) :
    FixedFieldGoldbach (K := ZMod 3) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨max N 2, fun F hF hdeg _ => ?_⟩
  have hn : 2 ≤ F.natDegree := le_trans (le_max_right N 2) hdeg
  exact hasGoldbachAtDegree_of_weighted_gt hF rfl hn
    (hN F hF (le_trans (le_max_left N 2) hdeg))

-- 公理审计
#print axioms hasGoldbachAtDegree_of_polyRepCount_pos
#print axioms hasGoldbachAtDegree_of_weighted_gt
#print axioms fixedFieldGoldbach_of_weighted_bound

end FormalDerivativeParity
