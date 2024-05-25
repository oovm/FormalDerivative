import Mathlib.Data.Fin.VecNotation

import FormalDerivativeParity.Families.Finite

/-!
# 多坐标验收：局部障碍与可容许

偏移组 `{0, 2, 4}` 被 `3` 整除：对每个 `n`，三项 `n`、`n + 2`、`n + 4`
中总有一项被 `3` 整除。全为素数时该项只能等于 `3`，于是只剩 `n = 3`
这一有限例外（`(3, 5, 7)`）。

偏移组 `{0, 2, 6}` 没有固定素数的局部阻碍：对每个素数 `p` 都存在 `n`
使三项都不被 `p` 整除。可容许只是没有局部障碍，不给素数元组下界。
-/

namespace FormalDerivativeParity

/-- 偏移组的 `k` 元组样本：`1 ≤ n ≤ X`，坐标为 `n + offset j`。 -/
def tupleSample (k : ℕ) (offset : Fin k → ℕ) (X : ℕ) : Sample k ℕ where
  support := Finset.Icc 1 X
  coord := fun n j => n + offset j
  weight := fun _ => 1

/-- 可容许：对每个素数 `p`，都有 `n` 使所有坐标都不被 `p` 整除。 -/
def Admissible {k : ℕ} (offset : Fin k → ℕ) : Prop :=
  ∀ p, Nat.Prime p → ∃ n, ∀ j, ¬ p ∣ n + offset j

/-- 负对照偏移组 `{0, 2, 4}`。 -/
def offset024 : Fin 3 → ℕ := ![0, 2, 4]

/-- 可容许样例偏移组 `{0, 2, 6}`。 -/
def offset026 : Fin 3 → ℕ := ![0, 2, 6]

/-- `n (n + 2) (n + 4)` 总能被 `3` 整除。 -/
theorem three_dvd_product_024 (n : ℕ) : 3 ∣ n * (n + 2) * (n + 4) := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have hdvd : 3 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd (n + 2)) (n + 4)
  · have hdvd : 3 ∣ n + 2 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod, h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd n) (n + 4)
  · have hdvd : 3 ∣ n + 4 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod, h]
    exact dvd_mul_of_dvd_right hdvd (n * (n + 2))

/-- `{0, 2, 4}` 三项全为素数时只能是 `(3, 5, 7)`。 -/
theorem triple_024_eq_three {n : ℕ}
    (h0 : Nat.Prime n) (h2 : Nat.Prime (n + 2)) (h4 : Nat.Prime (n + 4)) :
    n = 3 := by
  have hdiv := three_dvd_product_024 n
  have h3 : Nat.Prime 3 := by decide
  rcases (Nat.Prime.dvd_mul h3).mp hdiv with h | h
  · rcases (Nat.Prime.dvd_mul h3).mp h with h | h
    · exact (Nat.Prime.dvd_iff_eq h0 (by decide : (3 : ℕ) ≠ 1)).mp h
    · have hn : n + 2 = 3 :=
        (Nat.Prime.dvd_iff_eq h2 (by decide : (3 : ℕ) ≠ 1)).mp h
      have hn1 : n = 1 := by omega
      rw [hn1] at h0
      exact absurd h0 (by decide)
  · have hn : n + 4 = 3 :=
      (Nat.Prime.dvd_iff_eq h4 (by decide : (3 : ℕ) ≠ 1)).mp h
    omega

/-- `{0, 2, 4}` 的局部障碍：每个 `n` 都有一项被 `3` 整除。 -/
theorem exists_three_dvd_024 (n : ℕ) : ∃ j : Fin 3, 3 ∣ n + offset024 j := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h | h | h
  · refine ⟨0, ?_⟩
    have hdvd : 3 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr h
    simpa [offset024] using hdvd
  · refine ⟨1, ?_⟩
    have hdvd : 3 ∣ n + 2 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod, h]
    simpa [offset024] using hdvd
  · refine ⟨2, ?_⟩
    have hdvd : 3 ∣ n + 4 := by
      apply Nat.dvd_iff_mod_eq_zero.mpr
      rw [Nat.add_mod, h]
    simpa [offset024] using hdvd

/-- `{0, 2, 4}` 不可容许。 -/
theorem offset024_not_admissible : ¬ Admissible offset024 := by
  intro h
  obtain ⟨n, hn⟩ := h 3 (by decide : Nat.Prime 3)
  obtain ⟨j, hdvd⟩ := exists_three_dvd_024 n
  exact hn j hdvd

/-- `{0, 2, 4}` 的目标质量只剩 `n = 3` 一个解。 -/
theorem tupleTarget_024 (X : ℕ) (hX : 3 ≤ X) :
    (tupleSample 3 offset024 X).targetMass = 1 := by
  rw [Sample.targetMass_eq_primeMass, Sample.primeMass_eq_card _ (fun _ => rfl)]
  change ((Finset.Icc 1 X).filter
      (fun n => ∀ j, Nat.Prime ((tupleSample 3 offset024 X).coord n j))).card = 1
  have hfilter : (Finset.Icc 1 X).filter
      (fun n => ∀ j, Nat.Prime ((tupleSample 3 offset024 X).coord n j)) =
      (Finset.Icc 1 X).filter (fun n => n = 3) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · intro hp
      have hp0 : Nat.Prime n := by simpa [tupleSample, offset024] using hp 0
      have hp2 : Nat.Prime (n + 2) := by simpa [tupleSample, offset024] using hp 1
      have hp4 : Nat.Prime (n + 4) := by simpa [tupleSample, offset024] using hp 2
      exact triple_024_eq_three hp0 hp2 hp4
    · intro hn j
      rw [hn]
      fin_cases j
      · simpa [tupleSample, offset024] using (by decide : Nat.Prime 3)
      · simpa [tupleSample, offset024] using (by decide : Nat.Prime 5)
      · simpa [tupleSample, offset024] using (by decide : Nat.Prime 7)
  have hsingle : (Finset.Icc 1 X).filter (fun n => n = 3) = {3} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩
      rfl
    · intro hn
      subst hn
      exact ⟨⟨by norm_num, hX⟩, rfl⟩
  rw [hfilter, hsingle]
  simp

/-- `{0, 2, 6}` 对每个素数都取到避开零的剩余类。 -/
theorem offset026_admissible : Admissible offset026 := by
  intro p hp
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, by intro j; fin_cases j <;> decide⟩
  by_cases hp3 : p = 3
  · subst hp3
    exact ⟨2, by intro j; fin_cases j <;> decide⟩
  by_cases hp7 : p = 7
  · subst hp7
    exact ⟨2, by intro j; fin_cases j <;> decide⟩
  · refine ⟨1, ?_⟩
    intro j
    fin_cases j
    · change ¬ p ∣ 1
      exact fun h => hp.ne_one (Nat.dvd_one.mp h)
    · change ¬ p ∣ 3
      intro h
      have h3 : (3 : ℕ) = p :=
        (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 3) hp.ne_one).mp h
      exact hp3 h3.symm
    · change ¬ p ∣ 7
      intro h
      have h7 : (7 : ℕ) = p :=
        (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 7) hp.ne_one).mp h
      exact hp7 h7.symm

end FormalDerivativeParity
