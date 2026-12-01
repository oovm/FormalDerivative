import Mathlib.Tactic

import FormalDerivativeParity.Grading.Profile
import FormalDerivativeParity.Sieve.Indistinguishable

/-!
# 素数与半素数切片的有限传递

在同一个窗口、同一组非负权重下，把配对分成两片：

* `A`：次数 `(1, 1)`，两端都是素数；
* `B`：次数 `(1, 2)`，一端素数、另一端恰有两个素因子。

令 `S = A + B`、`Δ = A - B`。恒等式 `2A = S + Δ` 只是整数算术，
困难全部落在 `Δ` 的独立估计上：仅有 `S ≥ M > 0` 允许全部质量来自 `B`，
必须再有严格下界 `Δ > -M` 才能推出 `A > 0`。

推动问题所需的独立输入（本包均未实现）：

* 截断与范围：窗口端点、样本权重与筛层必须固定在同一范围；
* 筛层：非负权重的上界与局部密度；
* 主项：`A + B` 的正下界来源；
* 误差：`A - B` 的符号差估计及其相对主项的界；
* 统一参数：上述估计对每个 `N` 或每个 `X` 必须共用同一组常数，不能逐点重选。

本模块只证明有限恒等式与条件性传递，不把 `A > 0` 改写为额外假设，
也不把陈氏定理或所需符号差估计设成已实现。`B` 取精确的 `(1, 2)` 切片，
而不是 `Ω ≤ 2` 的整个范围。
-/

namespace FormalDerivativeParity

namespace Sample

variable {ι : Type*}

/-- 素数对质量 `A`：次数 `(1, 1)`。 -/
def primeCountMass (S : Sample 2 ι) : ℤ :=
  (S.profile (fun _ => 1) : ℤ)

/-- 半素数配对质量 `B`：次数 `(1, 2)`。 -/
def almostPrimeMass (S : Sample 2 ι) : ℤ :=
  (S.profile (fun j => if j = (0 : Fin 2) then 1 else 2) : ℤ)

/-- 同一窗口下的总量 `A + B`。 -/
def chenMass (S : Sample 2 ι) : ℤ :=
  S.primeCountMass + S.almostPrimeMass

/-- 带符号差 `A - B`。 -/
def signedDiff (S : Sample 2 ι) : ℤ :=
  S.primeCountMass - S.almostPrimeMass

/-- 有限恒等式 `2A = (A + B) + (A - B)`。 -/
theorem two_mul_primeCountMass (S : Sample 2 ι) :
    2 * S.primeCountMass = S.chenMass + S.signedDiff := by
  unfold chenMass signedDiff
  ring

/-- 总量下界加上严格负差界，推出素数质量为正。 -/
theorem primeCountMass_pos_of_bounds {S : Sample 2 ι} {M : ℤ}
    (hS : M ≤ S.chenMass) (hΔ : -M < S.signedDiff) :
    0 < S.primeCountMass := by
  have h := S.two_mul_primeCountMass
  linarith

end Sample

/-- 单点 `(2, 9)`：`A = 0`，`B = 1`，总量为 `1`，符号差为 `-1`。 -/
theorem primeCountMass_two_nine :
    (Sample.pairSingleton 2 9).primeCountMass = 0 := by
  unfold Sample.primeCountMass
  rw [Sample.profile_pairSingleton]
  simp [(by decide : Nat.Prime 2)]

theorem almostPrimeMass_two_nine :
    (Sample.pairSingleton 2 9).almostPrimeMass = 1 := by
  unfold Sample.almostPrimeMass
  rw [Sample.profile_pairSingleton]
  simp [omega_nine, (by decide : Nat.Prime 2)]

theorem chenMass_two_nine :
    (Sample.pairSingleton 2 9).chenMass = 1 := by
  unfold Sample.chenMass
  rw [primeCountMass_two_nine, almostPrimeMass_two_nine]
  norm_num

theorem signedDiff_two_nine :
    (Sample.pairSingleton 2 9).signedDiff = -1 := by
  unfold Sample.signedDiff
  rw [primeCountMass_two_nine, almostPrimeMass_two_nine]
  norm_num

/-- 只有总量下界不够：`(2, 9)` 取 `M = 1` 时 `S ≥ M` 且 `Δ = -M`，但 `A = 0`。
这说明传递引理中的严格不等式不能放宽。 -/
theorem total_bound_alone_insufficient :
    (Sample.pairSingleton 2 9).primeCountMass = 0 ∧
      (Sample.pairSingleton 2 9).chenMass = 1 ∧
      (Sample.pairSingleton 2 9).signedDiff = -1 :=
  ⟨primeCountMass_two_nine, chenMass_two_nine, signedDiff_two_nine⟩

/-- `Ω 49 = 2`，用于把 `(47, 49)` 定位到 `(1, 2)` 切片。 -/
theorem omega_fortyNine : omega 49 = 2 := by
  have hpow : (49 : ℕ) = 7 ^ 2 := by norm_num
  rw [hpow]
  exact omega_prime_pow (by decide : Nat.Prime 7) (by norm_num)

theorem primeCountMass_fortySeven_fortyNine :
    (Sample.pairSingleton 47 49).primeCountMass = 0 := by
  unfold Sample.primeCountMass
  rw [Sample.profile_pairSingleton]
  simp [omega_prime (by decide : Nat.Prime 47), omega_fortyNine]

theorem almostPrimeMass_fortySeven_fortyNine :
    (Sample.pairSingleton 47 49).almostPrimeMass = 1 := by
  unfold Sample.almostPrimeMass
  rw [Sample.profile_pairSingleton]
  simp [omega_prime (by decide : Nat.Prime 47), omega_fortyNine]

theorem primeCountMass_fiftyNine_sixtyOne :
    (Sample.pairSingleton 59 61).primeCountMass = 1 := by
  unfold Sample.primeCountMass
  rw [Sample.profile_pairSingleton]
  simp [omega_prime (by decide : Nat.Prime 59), omega_prime (by decide : Nat.Prime 61)]

theorem almostPrimeMass_fiftyNine_sixtyOne :
    (Sample.pairSingleton 59 61).almostPrimeMass = 0 := by
  unfold Sample.almostPrimeMass
  rw [Sample.profile_pairSingleton]
  simp [omega_prime (by decide : Nat.Prime 59), omega_prime (by decide : Nat.Prime 61)]

theorem signedDiff_fortySeven_fortyNine :
    (Sample.pairSingleton 47 49).signedDiff = -1 := by
  unfold Sample.signedDiff
  rw [primeCountMass_fortySeven_fortyNine, almostPrimeMass_fortySeven_fortyNine]
  norm_num

theorem signedDiff_fiftyNine_sixtyOne :
    (Sample.pairSingleton 59 61).signedDiff = 1 := by
  unfold Sample.signedDiff
  rw [primeCountMass_fiftyNine_sixtyOne, almostPrimeMass_fiftyNine_sixtyOne]
  norm_num

/-- **带符号差的观测反例**：只看 `2`、`3`、`5` 是否整除时，`(47, 49)` 与
`(59, 61)` 不可区分，但它们的 `A - B` 分别取 `-1` 与 `+1`。
因此任何只依赖这组局部整除标志、且不预先知道素数对个数的估计，都无法给出
`A - B` 的符号下界；要推动独立差值估计，必须引入这组观测之外的额外观测。 -/
theorem signed_collision_undetermined :
    Indistinguishable {2, 3, 5} (47, 49) (59, 61) ∧
      (Sample.pairSingleton 47 49).signedDiff = -1 ∧
      (Sample.pairSingleton 59 61).signedDiff = 1 :=
  ⟨indistinguishable_fortySeven_fortyNine, signedDiff_fortySeven_fortyNine,
    signedDiff_fiftyNine_sixtyOne⟩

end FormalDerivativeParity
