import FormalDerivativeParity.Problems.RepToTriple

/-!
# 三元组样本空间的基数

`RepToTriple` 把 `R(H³)` 化为三元组计数。本模块给出该样本空间的精确大小：

* `card_degreeLT_nat`：`deg < h` 的多项式共 `3^h` 个；
* `card_monicDeg_nat`：`n` 次首一多项式共 `3^n` 个；
* `card_cubeTriple`：`A, B ∈ degreeLT h`、`C` 首一 `deg C = h-1` 的三元组共
  `3^(3h-1)` 个（`h ≥ 1`）。

这是三元组问题的主项分母：结合双类局部因子，坏类在每个 `(B,C)` 切片里恰占 `3^{-e}`。
-/

namespace FormalDerivativeParity

open Polynomial

/-- `deg < h` 的多项式个数。 -/
theorem card_degreeLT_nat (h : ℕ) : Nat.card (Polynomial.degreeLT (ZMod 3) h) = 3 ^ h := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) h).toEquiv]
  simp

/-- `n` 次首一多项式个数。 -/
theorem card_monicDeg_nat {n : ℕ} :
    Nat.card {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = n} = 3 ^ n := by
  rw [Nat.card_eq_fintype_card, card_monicDeg]
  simp

/-- 三元组样本空间的大小：`3^(3h-1)`。 -/
theorem card_cubeTriple {h : ℕ} (hh : 1 ≤ h) :
    Nat.card (CubeTriple h) = 3 ^ (3 * h - 1) := by
  classical
  calc Nat.card (CubeTriple h)
      = Nat.card (Polynomial.degreeLT (ZMod 3) h) *
          Nat.card (Polynomial.degreeLT (ZMod 3) h ×
            {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}) :=
        Nat.card_prod (α := Polynomial.degreeLT (ZMod 3) h)
          (β := Polynomial.degreeLT (ZMod 3) h ×
            {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1})
    _ = Nat.card (Polynomial.degreeLT (ZMod 3) h) *
          (Nat.card (Polynomial.degreeLT (ZMod 3) h) *
            Nat.card {C : (ZMod 3)[X] // C.Monic ∧ C.natDegree = h - 1}) := by
        rw [Nat.card_prod]
    _ = 3 ^ h * (3 ^ h * 3 ^ (h - 1)) := by
        rw [card_degreeLT_nat, card_monicDeg_nat]
    _ = 3 ^ (3 * h - 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega

-- 公理审计
#print axioms card_degreeLT_nat
#print axioms card_monicDeg_nat
#print axioms card_cubeTriple

end FormalDerivativeParity
