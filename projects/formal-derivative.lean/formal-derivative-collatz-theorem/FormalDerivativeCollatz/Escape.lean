import FormalDerivativeCollatz.OrbitBudget

/-!
# 不重复轨道在每个时间区间内都需要大的输入偏导

R 个互异的正整数不能都小于 R。在 [R,2R) 内选出一个大端点，
对截至该时刻的同一条轨道用累计修正界。由此得出偏导增长的必要条件，
没有把大偏导当成轨道存在的充分条件。
-/

namespace FormalDerivativeCollatz

open Finset

private theorem large_endpoint (x : ℕ → ℕ) (hi : Function.Injective x)
    (ho : ∀ i, 1 < x i) (R : ℕ) (hR : 0 < R) :
    ∃ r, R ≤ r ∧ r < 2 * R ∧ R ≤ x r := by
  by_contra! hb
  have hsub : (Ico R (2 * R)).image x ⊆ Ico 1 R := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
    obtain ⟨hl, hu⟩ := mem_Ico.mp hr
    exact mem_Ico.mpr ⟨(ho r).le, hb r hl hu⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hi, Nat.card_Ico, Nat.card_Ico] at hc
  omega

/-- 每个区间 [R,2R) 均有一个前缀，其输入偏导至少为
R^(5/6) / (5^(1/6) x₀)。整个论证只使用自然数。 -/
theorem escape_window (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i) ∧ 1 < x i) (hi : Function.Injective x)
    (R : ℕ) (hR : 0 < R) :
    ∃ r, R ≤ r ∧ r < 2 * R ∧
      R ^ 5 * (2 ^ (∑ i ∈ range r, a i)) ^ 6 ≤ 5 * (3 ^ r * x 0) ^ 6 := by
  obtain ⟨r, hl, hu, hx⟩ := large_endpoint x hi (fun i => (ho i).2) R hR
  refine ⟨r, hl, hu, ?_⟩
  have hb := orbit_correction_bound x a r 1 (fun i _ => h i) (fun i _ => ho i) hi.injOn
  rw [one_mul] at hb
  apply Nat.le_of_mul_le_mul_left _ hR
  calc
    _ = (2 ^ (∑ i ∈ range r, a i) * R) ^ 6 := by ring
    _ ≤ (2 ^ (∑ i ∈ range r, a i) * x r) ^ 6 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hx) 6
    _ ≤ _ := hb
    _ ≤ (5 * R) * (3 ^ r * x 0) ^ 6 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- 对任意起始时刻和任意给定倍率，后面总有一个前缀的偏导超过该倍率。
量词中的 x 和 a 始终固定。 -/
theorem escape_unbounded_multiplier (x a : ℕ → ℕ)
    (h : ∀ i, 2 ^ a i * x (i + 1) = 3 * x i + 1)
    (ho : ∀ i, Odd (x i) ∧ 1 < x i) (hi : Function.Injective x)
    (k C : ℕ) :
    ∃ r, k ≤ r ∧ C * 2 ^ (∑ i ∈ range r, a i) < 3 ^ r := by
  let R := 5 * (C * x 0) ^ 6 + k + 1
  have hR : 0 < R := by unfold R; omega
  obtain ⟨r, hl, -, hb⟩ := escape_window x a h ho hi R hR
  refine ⟨r, le_trans (show k ≤ R by unfold R; omega) hl, ?_⟩
  by_contra! hsmall
  have hbig : 5 * (C * x 0) ^ 6 < R ^ 5 := by
    have he : R ≤ R ^ 5 := Nat.le_self_pow (by decide) R
    exact lt_of_lt_of_le (by unfold R; omega) he
  apply (not_lt_of_ge hb)
  calc
    _ ≤ 5 * (C * 2 ^ (∑ i ∈ range r, a i) * x 0) ^ 6 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hsmall) 6)
    _ = 5 * (C * x 0) ^ 6 * (2 ^ (∑ i ∈ range r, a i)) ^ 6 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right hbig (by positivity)

end FormalDerivativeCollatz
