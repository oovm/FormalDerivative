import FormalDerivativeParity.Grading.Profile
import FormalDerivativeParity.Sieve.LocalData

/-!
# 不可区分反例

只看 `2`、`3`、`5` 是否整除两个端点时，`(47, 49)` 与 `(59, 61)` 的观测完全相同：
四个端点都不被这三个素数整除。但 `49 = 7 ^ 2`，所以左对是 `(1, 2)` 次，
右对才是 `(1, 1)` 次。任何只依赖这组局部整除标志的判别函数都无法区分二者。

第二个反例针对符号投影：`(2, 3)` 与 `(4, 9)` 的 `Σ λ(a) λ(b)` 都等于 `1`，
但前者的目标系数是 `1`，后者是 `0`。这说明一次符号求和不恢复目标系数。

这两个有限反例只否定相应观测的恢复能力，不冒充经典渐近筛法的奇偶屏障定理。
-/

namespace FormalDerivativeParity

/-- 目标：配对两端的因子次数都为 `1`。 -/
def primePairTarget (x : ℕ × ℕ) : Prop :=
  omega x.1 = 1 ∧ omega x.2 = 1

/-- `(47, 49)` 的第二端是 `7 ^ 2`，不是素数对。 -/
theorem target_fortySeven_fortyNine : ¬ primePairTarget (47, 49) := by
  rintro ⟨-, h49⟩
  have h49' : omega 49 = 2 := by
    have hpow : (49 : ℕ) = 7 ^ 2 := by norm_num
    rw [hpow]
    exact omega_prime_pow (by decide : Nat.Prime 7) (by norm_num)
  exact absurd (h49.symm.trans h49') (by norm_num)

/-- `(59, 61)` 是素数对。 -/
theorem target_fiftyNine_sixtyOne : primePairTarget (59, 61) :=
  ⟨omega_prime (by decide : Nat.Prime 59), omega_prime (by decide : Nat.Prime 61)⟩

theorem localDivisors_235_47 : localDivisors {2, 3, 5} 47 = ∅ := by decide

theorem localDivisors_235_49 : localDivisors {2, 3, 5} 49 = ∅ := by decide

theorem localDivisors_235_59 : localDivisors {2, 3, 5} 59 = ∅ := by decide

theorem localDivisors_235_61 : localDivisors {2, 3, 5} 61 = ∅ := by decide

/-- 只看 `2`、`3`、`5` 时，两对配对的观测相同。 -/
theorem indistinguishable_fortySeven_fortyNine :
    Indistinguishable {2, 3, 5} (47, 49) (59, 61) := by
  unfold Indistinguishable observation
  rw [localDivisors_235_47, localDivisors_235_49, localDivisors_235_59,
    localDivisors_235_61]

theorem localDivisors_2357_47 : localDivisors {2, 3, 5, 7} 47 = ∅ := by decide

theorem localDivisors_2357_49 : localDivisors {2, 3, 5, 7} 49 = {7} := by decide

theorem localDivisors_2357_59 : localDivisors {2, 3, 5, 7} 59 = ∅ := by decide

theorem localDivisors_2357_61 : localDivisors {2, 3, 5, 7} 61 = ∅ := by decide

/-- 把 `7` 加入观测后，同一对例子被区分开：旧碰撞不保留。 -/
theorem refined_observation_separates :
    observation {2, 3, 5, 7} (47, 49) ≠ observation {2, 3, 5, 7} (59, 61) := by
  unfold observation
  rw [localDivisors_2357_47, localDivisors_2357_49, localDivisors_2357_59,
    localDivisors_2357_61]
  simp

/-- 不存在只依赖 `2`、`3`、`5` 整除标志的判别函数能辨认这一对目标。 -/
theorem no_local_discriminator :
    ¬ ∃ f : Finset ℕ × Finset ℕ → Bool,
      ∀ x : ℕ × ℕ, f (observation {2, 3, 5} x) = true ↔ primePairTarget x := by
  rintro ⟨f, hf⟩
  have h47 : f (observation {2, 3, 5} (47, 49)) = false := by
    have hne : f (observation {2, 3, 5} (47, 49)) ≠ true := by
      intro ht
      exact target_fortySeven_fortyNine ((hf (47, 49)).mp ht)
    cases hval : f (observation {2, 3, 5} (47, 49)) with
    | false => rfl
    | true => exact absurd hval hne
  have h59 : f (observation {2, 3, 5} (59, 61)) = true :=
    (hf (59, 61)).mpr target_fiftyNine_sixtyOne
  have heq := observation_agrees indistinguishable_fortySeven_fortyNine f
  rw [heq, h59] at h47
  nomatch h47

theorem targetMass_onePair_two_three : (Sample.pairSingleton 2 3).targetMass = 1 := by
  simp [Sample.targetMass, Sample.pairSingleton]
  decide

theorem targetMass_onePair_four_nine : (Sample.pairSingleton 4 9).targetMass = 0 := by
  simp [Sample.targetMass, Sample.pairSingleton]
  decide

theorem signedPairMass_onePair_two_three : signedPairMass (Sample.pairSingleton 2 3) = 1 := by
  simp [signedPairMass, Sample.pairSingleton, liouville_two, liouville_three]

theorem signedPairMass_onePair_four_nine : signedPairMass (Sample.pairSingleton 4 9) = 1 := by
  simp [signedPairMass, Sample.pairSingleton, liouville_four, liouville_nine]

/-- 符号投影相同而目标系数不同：一次符号求和不恢复 `[uv]` 系数。 -/
theorem sign_projection_collision :
    signedPairMass (Sample.pairSingleton 2 3) = signedPairMass (Sample.pairSingleton 4 9) ∧
      (Sample.pairSingleton 2 3).targetMass ≠ (Sample.pairSingleton 4 9).targetMass := by
  rw [signedPairMass_onePair_two_three, signedPairMass_onePair_four_nine,
    targetMass_onePair_two_three, targetMass_onePair_four_nine]
  norm_num

end FormalDerivativeParity
