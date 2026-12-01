import FormalDerivativeParity.Families.Finite

/-!
# 固定和：强哥德巴赫陈述

对偶数 `N ≥ 4`，取有序分拆 `1 ≤ n < N`、坐标 `(n, N - n)`。
目标质量逐 `N` 为正，恰好等价于每个这样的 `N` 都有一对素数分拆。
从有序表示转无序表示时须处理对角项 `n = N - n`。

平均意义下的正性不能替代逐 `N` 的结论；本模块只陈述逐 `N` 等价。
-/

namespace FormalDerivativeParity

/-- 固定和 `N` 的有序分拆样本：`1 ≤ n < N`，坐标 `(n, N - n)`。 -/
def goldbachSample (N : ℕ) : Sample 2 ℕ where
  support := Finset.Ico 1 N
  coord := fun n j => if j = (0 : Fin 2) then n else N - n
  weight := fun _ => 1

/-- 固定和 `N` 的目标质量精确等于素数分拆个数。 -/
theorem goldbachTarget_eq_card (N : ℕ) :
    (goldbachSample N).targetMass =
      ((Finset.Ico 1 N).filter (fun n => Nat.Prime n ∧ Nat.Prime (N - n))).card := by
  rw [Sample.targetMass_eq_primeMass, Sample.primeMass_eq_card _ (fun _ => rfl)]
  change ((Finset.Ico 1 N).filter
      (fun n => ∀ j, Nat.Prime ((goldbachSample N).coord n j))).card =
    ((Finset.Ico 1 N).filter (fun n => Nat.Prime n ∧ Nat.Prime (N - n))).card
  congr 1
  apply Finset.filter_congr
  intro n _
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · simpa [goldbachSample] using hp (0 : Fin 2)
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [goldbachSample, hne] using hp (1 : Fin 2)
  · rintro ⟨hp0, hp1⟩ j
    fin_cases j
    · simpa [goldbachSample] using hp0
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [goldbachSample, hne] using hp1

/-- 强哥德巴赫陈述：每个偶数 `N ≥ 4` 至少有一个有序素数分拆。 -/
def GoldbachStatement : Prop :=
  ∀ N, 4 ≤ N → Even N → ∃ n, 1 ≤ n ∧ n < N ∧ Nat.Prime n ∧ Nat.Prime (N - n)

/-- 逐 `N` 的目标质量正性与强哥德巴赫陈述等价。 -/
theorem goldbachTarget_pos_iff :
    (∀ N, 4 ≤ N → Even N → 0 < (goldbachSample N).targetMass) ↔ GoldbachStatement := by
  constructor
  · intro h N hN he
    have hpos := h N hN he
    rw [goldbachTarget_eq_card] at hpos
    obtain ⟨n, hnmem⟩ := Finset.card_pos.mp hpos
    obtain ⟨hnIco, hp⟩ := Finset.mem_filter.mp hnmem
    obtain ⟨hn1, hnlt⟩ := Finset.mem_Ico.mp hnIco
    exact ⟨n, hn1, hnlt, hp.1, hp.2⟩
  · intro h N hN he
    obtain ⟨n, hn1, hnlt, hp1, hp2⟩ := h N hN he
    rw [goldbachTarget_eq_card]
    apply Finset.card_pos.mpr
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn1, hnlt⟩, hp1, hp2⟩⟩

/-- `N = 4` 有一个有序表示：`(2, 2)`。 -/
theorem goldbachTarget_four : (goldbachSample 4).targetMass = 1 := by
  rw [goldbachTarget_eq_card]
  decide

/-- `N = 10` 有三个有序表示：`(3, 7)`、`(5, 5)`、`(7, 3)`。 -/
theorem goldbachTarget_ten : (goldbachSample 10).targetMass = 3 := by
  rw [goldbachTarget_eq_card]
  decide

end FormalDerivativeParity
