import FormalDerivativeParity.Grading.Graded

/-!
# 加法配对的共享接口

整数侧的 `(n, n + h)` 与多项式侧的 `(f, f + h)` 都给出一个由表面加法指定的
配对族；两端的乘法分解则由同一个 `FactorGrading` 读取。

本接口只记录配对、权重与次数，不把表面加法误当成幺半群乘法：
`n + h` 与 `f + h` 由调用者提供，`grade` 只在各自的乘法幺半群上使用。

两个多项式极限必须分开：

* 固定次数 `d`、增大域大小 `q`；
* 固定 `q`、增大次数 `d`。

整数渐近定理既不是前者的推论，也不是后者的推论。
-/

namespace FormalDerivativeParity

/-- 带因子分级的加法配对样本。 -/
structure PairSample {M : Type*} [CommMonoid M] (G : FactorGrading M) (ι : Type*) where
  /-- 参与统计的指标。 -/
  support : Finset ι
  /-- 配对左端。 -/
  left : ι → M
  /-- 配对右端；由表面加法关系给出。 -/
  right : ι → M
  /-- 每个配对的非负整数权重。 -/
  weight : ι → ℕ

namespace PairSample

variable {M : Type*} [CommMonoid M] {G : FactorGrading M} {ι : Type*}

/-- 次数直方图：两端次数逐项等于 `g` 的权重和。 -/
def profile (S : PairSample G ι) (g : ℕ × ℕ) : ℕ :=
  (S.support.filter fun i => (G.grade (S.left i), G.grade (S.right i)) = g).sum S.weight

/-- 目标质量：两端次数都为 `1` 的权重和。 -/
def targetMass (S : PairSample G ι) : ℕ :=
  (S.support.filter fun i => G.grade (S.left i) = 1 ∧ G.grade (S.right i) = 1).sum S.weight

/-- 目标质量是直方图在 `(1, 1)` 处的系数。 -/
theorem profile_target (S : PairSample G ι) :
    S.profile (1, 1) = S.targetMass := rfl

/-- 单位权重时，目标质量等于配对个数。 -/
theorem targetMass_eq_card (S : PairSample G ι) (hunit : ∀ i, S.weight i = 1) :
    S.targetMass = (S.support.filter fun i =>
      G.grade (S.left i) = 1 ∧ G.grade (S.right i) = 1).card := by
  simp [targetMass, hunit]

end PairSample

end FormalDerivativeParity
