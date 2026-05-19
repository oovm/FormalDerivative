import FormalDerivativeRiemann.KummerCubicBombieriDeltaGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的鸽巢碰撞：任意次数（逻辑块 S26）

把 S8b-3d1 的碰撞计数从 `deg D = 4` 推广到任意 `deg D = d`（`3 ∤ d`）：

`δ : (Fin m → Param3Gen F d n) → Param3Gen F d P`（`P = p^j·n + m + 2d`），
值域维数为 `P − d + 2`，定义域维数为 `m(n − d + 2)`。当
`m(n − d + 2) > P − d + 2` 时存在碰撞 `b ≠ b'`，`δ(b) = δ(b')`。

这是 Bombieri 辅助函数存在性论证的计数步骤；随后
`W = Σ (b_i − b'_i)·s_i^{p^E}` 非零（精确极点阶支配）且在全部 `F`-点上消失。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace CFunc3

variable {D : F[X]}

/-- **鸽巢碰撞（任意 `d`）**：`m(n−d+2) > P−d+2` 时存在 `b ≠ b'` 使 `δ(b) = δ(b')`。 -/
theorem exists_collision_gen {d : ℕ} (hD : D.natDegree = d) (hd : d % 3 ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP F p]
    {j n m : ℕ} (he1 : 0 < p ^ j) (h3 : 3 ∣ p ^ j - 1) (hn2d : 2 * d ≤ n) (hm : 1 ≤ m)
    (hPd : 2 * d ≤ p ^ j * n + m + 2 * d)
    (hcard_lt : (p ^ j * n + m + 2 * d) - d + 2 < m * (n - d + 2)) :
    ∃ b b' : Fin m → Param3Gen F d n, b ≠ b' ∧
      deltaGen (D := D) p d j n m b = deltaGen p d j n m b' := by
  classical
  have hcard_dom : Fintype.card (Fin m → Param3Gen F d n)
      = Fintype.card F ^ (m * (n - d + 2)) := by
    rw [Fintype.card_fun, Param3Gen.card_param3Gen hd hn2d, ← pow_mul, Fintype.card_fin,
      Nat.mul_comm]
  have hcard_cod : Fintype.card (Param3Gen F d (p ^ j * n + m + 2 * d))
      = Fintype.card F ^ ((p ^ j * n + m + 2 * d) - d + 2) :=
    Param3Gen.card_param3Gen hd hPd
  have hlt : Fintype.card (Param3Gen F d (p ^ j * n + m + 2 * d))
      < Fintype.card (Fin m → Param3Gen F d n) := by
    rw [hcard_dom, hcard_cod]
    exact Nat.pow_lt_pow_right (Fintype.one_lt_card) hcard_lt
  have hle : ∀ b : Fin m → Param3Gen F d n,
      poleOrder (deltaGen (D := D) p d j n m b) ≤ p ^ j * n + m + 2 * d := by
    intro b
    simpa [add_assoc] using poleOrder_delta_le_gen (D := D) hD hd p he1 h3 hn2d b
  obtain ⟨b, b', hne, henc⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun b => Param3Gen.ofCFunc hD hd (p ^ j * n + m + 2 * d) hPd
      (deltaGen (D := D) p d j n m b) (hle b)) hlt
  refine ⟨b, b', hne, ?_⟩
  have hcongr := congrArg (fun t => t.toCFunc D) henc
  rwa [Param3Gen.toCFunc_ofCFunc hD hd (p ^ j * n + m + 2 * d) hPd
      (deltaGen (D := D) p d j n m b) (hle b),
    Param3Gen.toCFunc_ofCFunc hD hd (p ^ j * n + m + 2 * d) hPd
      (deltaGen (D := D) p d j n m b') (hle b')] at hcongr

end CFunc3

end FormalDerivativeRiemann
