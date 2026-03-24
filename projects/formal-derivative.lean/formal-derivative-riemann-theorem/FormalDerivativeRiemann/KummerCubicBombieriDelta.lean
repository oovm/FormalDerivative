import FormalDerivativeRiemann.KummerCubicBombieriToolkit
import FormalDerivativeRiemann.KummerCubicBombieriParam

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 的 `δ` 编码与辅助函数 `W`（逻辑块 S8b-3c2）

* `delta p j n m b = Σ_i (b_i)^{p^j} · s_i`：参数空间到函数空间的扭幂编码；
* `Wof p E m c = Σ_i c_i · s_i^{p^E}`：Bombieri 辅助函数；
* 极点阶上界（`t ≥ 8`）：
  - `poleOrder_delta_le`：`≤ p^j·n + (m+2)`；
  - `poleOrder_Wof_le`：`≤ n + p^E·(m+2)`（`∀i, poleOrder(c_i) ≤ n`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F]

namespace CFunc3

variable {D : F[X]}

/-- `smonoWeight i ≤ i + 3`。 -/
theorem smonoWeight_le (i : ℕ) : smonoWeight i ≤ i + 3 := by
  rcases lt_or_ge i 3 with hi | hi
  · interval_cases i <;> simp [smonoWeight]
  · rw [smonoWeight_ge_three hi]

/-- 扭幂编码 `δ(b) = Σ_i b_i^{p^j} · s_i`。 -/
noncomputable def delta (p : ℕ) [Fact p.Prime] [CharP F p] (j n m : ℕ)
    (b : Fin m → Param3 F n) : CFunc3 D :=
  ∑ i : Fin m, mul (powFrob p j ((b i).toCFunc D)) (smono3 i)

/-- 辅助函数 `W = Σ_i c_i · s_i^{p^E}`。 -/
noncomputable def Wof (p : ℕ) [Fact p.Prime] [CharP F p] (E m : ℕ)
    (c : Fin m → CFunc3 D) : CFunc3 D :=
  ∑ i : Fin m, mul (c i) (powFrob p E (smono3 i))

/-- **`δ` 的极点阶上界**：`poleOrder(δ(b)) ≤ p^j·n + (m+2)`（`n ≥ 8`）。 -/
theorem poleOrder_delta_le (hD : D.natDegree = 4) (p : ℕ) [Fact p.Prime] [CharP F p]
    {j n m : ℕ} (he1 : 0 < p ^ j) (h3 : 3 ∣ p ^ j - 1) (hn : 8 ≤ n) (hm : 1 ≤ m)
    (b : Fin m → Param3 F n) :
    poleOrder (delta (D := D) p j n m b) ≤ p ^ j * n + (m + 2) := by
  refine poleOrder_sum_le_of_forall_le (D := D) hD Finset.univ _ (M := p ^ j * n + (m + 2)) ?_
  intro i _
  refine (poleOrder_mul_le _ _).trans ?_
  have h1 : poleOrder (powFrob p j ((b i).toCFunc D)) ≤ p ^ j * n :=
    (poleOrder_powFrob_le (p := p) hD he1 h3 _).trans
      (Nat.mul_le_mul_left _ (Param3.poleOrder_toCFunc_le hD hn (b i)))
  have h2 : poleOrder (smono3 (D := D) (i : ℕ)) ≤ m + 2 := by
    rw [poleOrder_smono3 hD]
    have hi : (i : ℕ) < m := i.isLt
    have := smonoWeight_le (i : ℕ)
    omega
  omega

/-- **`W` 的极点阶上界**：`poleOrder(Wof c) ≤ n + p^E·(m+2)`。 -/
theorem poleOrder_Wof_le (hD : D.natDegree = 4) (p : ℕ) [Fact p.Prime] [CharP F p]
    {E m n : ℕ} (hm : 1 ≤ m) (h3E : 3 ∣ p ^ E - 1) {c : Fin m → CFunc3 D}
    (hc : ∀ i, poleOrder (c i) ≤ n) :
    poleOrder (Wof (D := D) p E m c) ≤ n + p ^ E * (m + 2) := by
  refine poleOrder_sum_le_of_forall_le (D := D) hD Finset.univ _
    (M := n + p ^ E * (m + 2)) ?_
  intro i _
  refine (poleOrder_mul_le _ _).trans ?_
  have h1 : poleOrder (powFrob p E (smono3 (D := D) (i : ℕ))) ≤ p ^ E * (m + 2) := by
    rw [poleOrder_powFrob_smono3 (D := D) hD (pow_pos (Fact.out : p.Prime).pos E) h3E]
    exact Nat.mul_le_mul_left _ (by
      have hi : (i : ℕ) < m := i.isLt
      have := smonoWeight_le (i : ℕ)
      omega)
  have h2 := hc i
  omega

end CFunc3

end FormalDerivativeRiemann
