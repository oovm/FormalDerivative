import FormalDerivativeParity.Problems.F3TraceHighEnd
import Mathlib

/-!
# 固定三元域高次端候选集的量化

承接 `F3TraceHighEnd`。本模块把蓝图 §2 的量化声明逐步机器化，避免域扩张实例摩擦：

* `trace_surjective_zmod3`：迹 $\operatorname{Tr}_{\mathbb F_{3^n}/\mathbb F_3}$ 满射（有限域可分）；
* `exists_trace_one`：每个 $n>0$ 都有 $\beta$ 使 $\operatorname{Tr}(\beta)=1$——合法高次端非空。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial

/-- 迹满射：有限域扩张可分，`Algebra.trace_surjective` 适用。 -/
theorem trace_surjective_zmod3 {n : ℕ} (hn : 0 < n) :
    Function.Surjective (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  classical
  exact Algebra.trace_surjective (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)

/-- **合法高次端非空**：每个 $n>0$ 存在 $\beta\in\mathbb F_{3^n}$ 使 $\operatorname{Tr}(\beta)=1$。 -/
theorem exists_trace_one {n : ℕ} (hn : 0 < n) :
    ∃ β : FiniteField.Extension (ZMod 3) 3 n,
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  classical
  obtain ⟨β, hβ⟩ := trace_surjective_zmod3 hn 1
  exact ⟨β, hβ⟩

end FormalDerivativeParity
