import FormalDerivativeParity.Families.Finite

/-!
# 固定差：孪生素数

固定差 `2`，取 `1 ≤ n ≤ X`，坐标 `(n, n + 2)`。目标质量是窗口内的孪生素数对数。
孪生素数无穷等价于目标质量随上界无界增长；本模块证明这一量词等价。

负对照 `X = 5` 的计数为 `2`：`(3, 5)` 与 `(5, 7)`。
换一般偶差时须重新检查局部条件，不能直接沿用这里的量词。
-/

namespace FormalDerivativeParity

/-- 孪生素数条件：`n` 与 `n + 2` 同为素数。 -/
def twinCondition (n : ℕ) : Prop := Nat.Prime n ∧ Nat.Prime (n + 2)

instance twinConditionDecidable : DecidablePred twinCondition :=
  fun n => inferInstanceAs (Decidable (Nat.Prime n ∧ Nat.Prime (n + 2)))

/-- 固定差窗口 `1 ≤ n ≤ X` 的配对样本。 -/
def twinSample (X : ℕ) : Sample 2 ℕ where
  support := Finset.Icc 1 X
  coord := fun n j => if j = (0 : Fin 2) then n else n + 2
  weight := fun _ => 1

/-- 窗口目标质量精确等于孪生素数对个数。 -/
theorem twinTarget_eq_card (X : ℕ) :
    (twinSample X).targetMass =
      ((Finset.Icc 1 X).filter twinCondition).card := by
  rw [Sample.targetMass_eq_primeMass, Sample.primeMass_eq_card _ (fun _ => rfl)]
  change ((Finset.Icc 1 X).filter
      (fun n => ∀ j, Nat.Prime ((twinSample X).coord n j))).card =
    ((Finset.Icc 1 X).filter twinCondition).card
  congr 1
  apply Finset.filter_congr
  intro n _
  constructor
  · intro hp
    refine ⟨?_, ?_⟩
    · simpa [twinSample] using hp (0 : Fin 2)
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [twinSample, hne] using hp (1 : Fin 2)
  · intro hp
    change Nat.Prime n ∧ Nat.Prime (n + 2) at hp
    intro j
    fin_cases j
    · simpa [twinSample] using hp.1
    · have hne : (1 : Fin 2) ≠ 0 := by decide
      simpa [twinSample, hne] using hp.2

/-- 孪生素数无穷：任意上界之后还有一对。 -/
def TwinPrimeUnbounded : Prop :=
  ∀ X, ∃ n, X ≤ n ∧ Nat.Prime n ∧ Nat.Prime (n + 2)

/-- 目标质量随窗口单调不减。 -/
theorem twinTarget_mono {X Y : ℕ} (h : X ≤ Y) :
    (twinSample X).targetMass ≤ (twinSample Y).targetMass := by
  rw [twinTarget_eq_card, twinTarget_eq_card]
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  exact Finset.Icc_subset_Icc_right h

/-- 孪生素数无穷等价于目标质量严格增长。 -/
theorem twinUnbounded_iff_growth :
    TwinPrimeUnbounded ↔
      ∀ X, ∃ Y, (twinSample X).targetMass < (twinSample Y).targetMass := by
  constructor
  · intro h X
    obtain ⟨n, hnX, hp0, hp2⟩ := h (X + 1)
    have hXn : X < n := by omega
    refine ⟨n, ?_⟩
    rw [twinTarget_eq_card, twinTarget_eq_card]
    have hsub : (Finset.Icc 1 X).filter twinCondition ⊆
        (Finset.Icc 1 n).filter twinCondition := by
      apply Finset.filter_subset_filter
      exact Finset.Icc_subset_Icc_right (by omega)
    have hmem : n ∈ (Finset.Icc 1 n).filter twinCondition := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      exact ⟨hp0, hp2⟩
    have hnot : n ∉ (Finset.Icc 1 X).filter twinCondition := by
      intro hn
      obtain ⟨hnIcc, -⟩ := Finset.mem_filter.mp hn
      obtain ⟨-, hnle⟩ := Finset.mem_Icc.mp hnIcc
      omega
    have hins : insert n ((Finset.Icc 1 X).filter twinCondition) ⊆
        (Finset.Icc 1 n).filter twinCondition := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hmem
      · exact hsub hm
    have hcard : (insert n ((Finset.Icc 1 X).filter twinCondition)).card =
        ((Finset.Icc 1 X).filter twinCondition).card + 1 :=
      Finset.card_insert_of_notMem hnot
    have hle := Finset.card_le_card hins
    omega
  · intro h X
    obtain ⟨Y, hlt⟩ := h X
    have hXY : X < Y := by
      by_contra hle
      have hYX : Y ≤ X := by omega
      have hmono := twinTarget_mono hYX
      omega
    rw [twinTarget_eq_card, twinTarget_eq_card] at hlt
    have hnotsub : ¬ (Finset.Icc 1 Y).filter twinCondition ⊆
        (Finset.Icc 1 X).filter twinCondition := by
      intro hsub
      have hcard := Finset.card_le_card hsub
      omega
    obtain ⟨n, hnt, hns⟩ := Finset.not_subset.mp hnotsub
    obtain ⟨hnIcc, hp⟩ := Finset.mem_filter.mp hnt
    obtain ⟨hn1, -⟩ := Finset.mem_Icc.mp hnIcc
    have hnX : X < n := by
      by_contra hle
      have hnle : n ≤ X := by omega
      exact hns (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnle⟩, hp⟩)
    exact ⟨n, le_of_lt hnX, hp.1, hp.2⟩

/-- `X = 5` 时有两对：`(3, 5)` 与 `(5, 7)`。 -/
theorem twinTarget_five : (twinSample 5).targetMass = 2 := by
  rw [twinTarget_eq_card]
  decide

end FormalDerivativeParity
