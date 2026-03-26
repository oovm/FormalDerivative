import FormalDerivativeRiemann.KummerCubicBombieriDelta

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的鸽巢碰撞（逻辑块 S8b-3d1）

`δ : (Fin m → Param3 F n) → Param3 F P`（`P = p^j·n + m + 2`）的值域维数为 `P − 2`，
定义域维数为 `m(n − 2)`。当 `m(n − 2) > P − 2` 时存在碰撞：

`∃ b ≠ b', δ(b) = δ(b')`。

这是 Bombieri 辅助函数存在性论证的计数步骤；随后
`W = Σ (b_i − b'_i)·s_i^{p^E}` 非零（精确极点阶支配）且在全部 `F`-点上消失。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace CFunc3

variable {D : F[X]}

/-- **鸽巢碰撞**：`m(n−2) > (p^j·n + m + 2) − 2` 时存在 `b ≠ b'` 使 `δ(b) = δ(b')`。 -/
theorem exists_collision (hD : D.natDegree = 4) (p : ℕ) [Fact p.Prime] [CharP F p]
    {j n m : ℕ} (he1 : 0 < p ^ j) (h3 : 3 ∣ p ^ j - 1) (hn : 8 ≤ n) (hm : 1 ≤ m)
    (hP8 : 8 ≤ p ^ j * n + m + 2)
    (hcard_lt : (p ^ j * n + m + 2) - 2 < m * (n - 2)) :
    ∃ b b' : Fin m → Param3 F n, b ≠ b' ∧ delta (D := D) p j n m b = delta p j n m b' := by
  classical
  have hcard_dom : Fintype.card (Fin m → Param3 F n)
      = Fintype.card F ^ (m * (n - 2)) := by
    rw [Fintype.card_fun, Param3.card_param3 hn, ← pow_mul, Fintype.card_fin,
      Nat.mul_comm]
  have hcard_cod : Fintype.card (Param3 F (p ^ j * n + m + 2))
      = Fintype.card F ^ ((p ^ j * n + m + 2) - 2) :=
    Param3.card_param3 hP8
  have hlt : Fintype.card (Param3 F (p ^ j * n + m + 2))
      < Fintype.card (Fin m → Param3 F n) := by
    rw [hcard_dom, hcard_cod]
    exact Nat.pow_lt_pow_right (Fintype.one_lt_card) hcard_lt
  have hle : ∀ b : Fin m → Param3 F n,
      poleOrder (delta (D := D) p j n m b) ≤ p ^ j * n + m + 2 :=
    fun b => poleOrder_delta_le (D := D) hD p he1 h3 hn hm b
  obtain ⟨b, b', hne, henc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun b => Param3.ofCFunc hD (p ^ j * n + m + 2) hP8
      (delta (D := D) p j n m b) (hle b)) hlt
  refine ⟨b, b', hne, ?_⟩
  have hcongr := congrArg (fun t => t.toCFunc D) henc
  rwa [Param3.toCFunc_ofCFunc hD (p ^ j * n + m + 2) hP8
      (delta (D := D) p j n m b) (hle b),
    Param3.toCFunc_ofCFunc hD (p ^ j * n + m + 2) hP8
      (delta (D := D) p j n m b') (hle b')] at hcongr

end CFunc3

end FormalDerivativeRiemann
