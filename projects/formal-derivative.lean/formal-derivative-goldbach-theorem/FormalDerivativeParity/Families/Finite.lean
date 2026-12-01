import FormalDerivativeParity.Grading.Omega

/-!
# 有限样本与目标质量

一次实验由一个有限指标集、每指标的若干正整数坐标与非负整数权重组成。
指标之间允许出现重复坐标；筛除条件用子样本表示。

目标质量统计所有坐标的因子次数都为 `1` 的样本权重。由 `Ω n = 1 ↔ n` 为素数，
目标质量精确等于“全坐标为素数”的权重和。
-/

namespace FormalDerivativeParity

/-- 有限样本：指标上的坐标与权重。 -/
structure Sample (k : ℕ) (ι : Type*) where
  /-- 参与统计的指标。 -/
  support : Finset ι
  /-- 每个指标上的 `k` 个非负整数坐标。 -/
  coord : ι → Fin k → ℕ
  /-- 每个指标的非负整数权重。 -/
  weight : ι → ℕ

namespace Sample

variable {k : ℕ} {ι : Type*}

/-- 单点配对样本：权重为 `1`，坐标为 `(a, b)`。 -/
def pairSingleton (a b : ℕ) : Sample 2 Unit where
  support := Finset.univ
  coord := fun _ j => if j = (0 : Fin 2) then a else b
  weight := fun _ => 1

/-- 单个坐标的因子次数。 -/
def grade (S : Sample k ι) (i : ι) (j : Fin k) : ℕ :=
  omega (S.coord i j)

/-- 样本点的完整次数向量。 -/
def grades (S : Sample k ι) (i : ι) : Fin k → ℕ :=
  fun j => omega (S.coord i j)

/-- 样本总权重。 -/
def mass (S : Sample k ι) : ℕ :=
  S.support.sum S.weight

/-- 目标质量：全部坐标的因子次数都为 `1` 的权重和。 -/
def targetMass (S : Sample k ι) : ℕ :=
  (S.support.filter fun i => ∀ j, omega (S.coord i j) = 1).sum S.weight

/-- 全部坐标都是素数的权重和。 -/
def primeMass (S : Sample k ι) : ℕ :=
  (S.support.filter fun i => ∀ j, Nat.Prime (S.coord i j)).sum S.weight

/-- 在同一个加法样本上，用 Euler 导数在各坐标的实际系数筛选目标。 -/
noncomputable def eulerMass (S : Sample k ι) : ℕ := by
  classical
  exact (S.support.filter fun i => ∀ j, eulerGrade (S.coord i j) = 1).sum S.weight

theorem targetMass_eq_eulerMass (S : Sample k ι) : S.targetMass = S.eulerMass := by
  classical
  simp only [eulerMass, eulerGrade_eq_omega, targetMass]

theorem eulerMass_eq_primeMass (S : Sample k ι) : S.eulerMass = S.primeMass := by
  classical
  unfold eulerMass primeMass
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [eulerGrade_one_iff_prime]

/-- 目标质量就是全坐标素数质量：`(1, …, 1)` 次精确辨认素数目标。 -/
theorem targetMass_eq_primeMass (S : Sample k ι) :
    S.targetMass = S.primeMass := by
  exact S.targetMass_eq_eulerMass.trans S.eulerMass_eq_primeMass

/-- 单位权重时，素数质量等于素数指标的个数。 -/
theorem primeMass_eq_card (S : Sample k ι) (hunit : ∀ i, S.weight i = 1) :
    S.primeMass =
      (S.support.filter fun i => ∀ j, Nat.Prime (S.coord i j)).card := by
  simp [primeMass, hunit]

end Sample

end FormalDerivativeParity
