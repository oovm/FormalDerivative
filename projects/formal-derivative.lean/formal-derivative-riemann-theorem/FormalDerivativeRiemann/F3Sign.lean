import FormalDerivativeRiemann.F3Family

/-!
# `𝔽₃` 的非零迹符号判别例

验收意见指出：对分裂三次模 `M = ∏(T-b_i)`，本组定义给出
`χ(T-t) = η(-1)η(M(t))`，所以 `c₁ = η(-1)Σ_t η(M(t))`。当 `q ≡ 3 (mod 4)` 时
`η(-1) = -1`，`-c₁` 与 `y² = M(T)` 的 Frobenius 迹差一个符号；对应曲线应取
`y² = -M(T)`。本文件用不可约三次模 `M = T³ + 2T + 1` 给出一个非零迹判别例。

* `m3Val x = x³ + 2x + 1`；`sumEtaM3 = Σ η(m3Val) = 3`。
* 仿射点数 `affineCount m3Val = 6`，加无穷远点 `pointCount m3Val = 7`；
  迹 `traceVal m3Val = 4 - 7 = -3`。
* 对 `-M`：`affineCount (-m3Val) = 0`，`pointCount = 1`，迹 `= 3`。
* `read1C = -3`，故导数读数的候选迹 `-read1C = 3`：
  它等于 `y² = -M(T)` 的迹，不等于 `y² = M(T)` 的迹。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial

/-- `M = T³ + 2T + 1`（不可约三次）。 -/
noncomputable def M3 : (ZMod 3)[X] :=
  X ^ 3 + C 2 * X + C 1

/-- `M` 的取值函数。 -/
def m3Val (x : ZMod 3) : ZMod 3 :=
  x ^ 3 + 2 * x + 1

/-- `M3.eval x = m3Val x`。 -/
theorem M3_eval (x : ZMod 3) : M3.eval x = m3Val x := by
  simp [M3, m3Val]

/-- 仿射点数 `Σ_x (1 + η(f(x)))`。 -/
def affineCount (v : ZMod 3 → ZMod 3) : ℤ :=
  ∑ x : ZMod 3, (1 + etaZ (v x))

/-- 射影点数：仿射点加无穷远点。 -/
def pointCount (v : ZMod 3 → ZMod 3) : ℤ :=
  affineCount v + 1

/-- `y² = f` 的 Frobenius 迹 `q + 1 - #E`。 -/
def traceVal (v : ZMod 3 → ZMod 3) : ℤ :=
  3 + 1 - pointCount v

/-- `Σ η(M(t)) = 3`。 -/
theorem sumEtaM3 : ∑ x : ZMod 3, etaZ (m3Val x) = 3 := by
  decide

/-- `y² = M(T)` 的仿射点数为 `6`。 -/
theorem affine_M3 : affineCount m3Val = 6 := by
  decide

/-- `y² = M(T)` 的射影点数为 `7`。 -/
theorem point_M3 : pointCount m3Val = 7 := by
  decide

/-- `y² = M(T)` 的迹为 `-3`。 -/
theorem trace_M3 : traceVal m3Val = -3 := by
  decide

/-- `y² = -M(T)` 的迹为 `3`。 -/
theorem trace_negM3 : traceVal (fun x => -(m3Val x)) = 3 := by
  decide

/-- 导数读数 `a = -c₁`；`c₁ = -3`，故候选迹为 `3`。 -/
theorem reading_trace : -(∑ t : ZMod 3, chiCZ ![-t, 1, 0]) = 3 := by
  rw [read1C]
  norm_num

/-- 符号判别：候选迹等于 `y² = -M(T)` 的迹，不等于 `y² = M(T)` 的迹。 -/
theorem sign_discriminated :
    -(∑ t : ZMod 3, chiCZ ![-t, 1, 0]) = traceVal (fun x => -(m3Val x)) ∧
      -(∑ t : ZMod 3, chiCZ ![-t, 1, 0]) ≠ traceVal m3Val := by
  constructor
  · rw [reading_trace, trace_negM3]
  · rw [reading_trace, trace_M3]
    norm_num

end FormalDerivativeRiemann
