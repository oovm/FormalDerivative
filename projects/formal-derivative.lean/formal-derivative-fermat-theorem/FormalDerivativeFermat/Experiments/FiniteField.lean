import FormalDerivativeFermat.Experiments.Unified
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# 有限域实验：同一域，改变指数

在 `𝔽₇` 上：

* `n = 3` 时没有非零解：非零立方只有 `1` 与 `-1`，两两之和仍不是非零立方；
* `n = 5` 时有解 `(1, 2, 3)`，因为 `1 + 2^5 = 3^5`。

域不变、普通导子也不变，结果却不同。共同结构是幂映射的像与加法关系的交集，
而不是特征本身。
-/

namespace FormalDerivative

section ZMod7

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- `𝔽₇` 上 `n = 3` 没有非零费马解。 -/
theorem zmod7_fermat_three_not_solvable : ¬ FermatSolvable 3 (ZMod 7) := by
  unfold FermatSolvable FermatTriple
  decide

/-- `𝔽₇` 上 `n = 5` 的幂映射满射。 -/
theorem zmod7_pow_five_surjective : Function.Surjective fun x : ZMod 7 => x ^ 5 := by
  decide

/-- `𝔽₇` 上 `n = 5` 有非零费马解。 -/
theorem zmod7_fermat_five_solvable : FermatSolvable 5 (ZMod 7) :=
  fermatSolvable_of_surjective_pow (K := ZMod 7) (n := 5) (by norm_num)
    zmod7_pow_five_surjective ⟨1, 2, by decide, by decide, by decide⟩

end ZMod7

end FormalDerivative
