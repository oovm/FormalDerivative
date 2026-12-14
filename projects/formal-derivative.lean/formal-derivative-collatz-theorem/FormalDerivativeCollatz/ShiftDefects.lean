import FormalDerivativeCollatz.RunPotential
import FormalDerivativeCollatz.MarkedPrefix

/-! 比较同一条互异轨道上相隔 d 步的两个起点。等词区间内，加一标记
完全抵消。输入偏导的分母整除起点差的一半；两起点同时受原初值控制。
允许任意正间隔和重叠窗口，不对指数词预设周期。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {x a : ℕ → ℕ}

theorem equal_word_potential (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {d : ℕ} (hd : 0 < d)
    (i t : ℕ) (he : ∀ k < t, a (i+k) = a (d+i+k)) :
    runPotential (x 0) (d+i+t+1) ≤ runRatio * runPotential (x 0) (d+i) := by
  have hw : branchBlock a i t = branchBlock a (d+i) t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [branchBlock_snoc,branchBlock_snoc,ih (fun k hk => he k (by omega)),he t (by omega)]
  have hs : 2 ^ (t+1) ≤ x i + 1 ∨ 2 ^ (t+1) ≤ x (d+i) + 1 := by
    by_cases ht : 0 < t
    · have hne : x i ≠ x (d+i) := hi.ne (by omega)
      rcases lt_or_gt_of_ne hne with hl|hl
      · obtain ⟨hg,hl'⟩ := branchBlock_separation x a h ho ht hw hl
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hl')
        exact Or.inr (by omega)
      · obtain ⟨hg,hl'⟩ := branchBlock_separation x a h ho ht hw.symm hl
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_succ hl')
        exact Or.inl (by omega)
    · have := Nat.odd_iff.mp (ho i)
      rw [show t = 0 by omega]
      exact Or.inl (by norm_num; omega)
  have hb : 2 ^ (d+i+t+1) ≤ 3 ^ (d+i) * (x 0+1) := by
    rw [Nat.add_assoc (d+i),pow_add]
    rcases hs with hs|hs
    · exact (Nat.mul_le_mul_left _ hs).trans (shifted_orbit_envelope x a h ho _ i (by omega))
    · exact (Nat.mul_le_mul_left _ hs).trans (shifted_orbit_envelope x a h ho _ _ le_rfl)
  have hr : (2:ℝ) ^ (d+i+t+1) ≤ 3 ^ (d+i) * (x 0+1 : ℝ) := by exact_mod_cast hb
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at hh
  have hg := sub_pos.mpr (Real.log_lt_log (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3))
  unfold runPotential runRatio
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith only [mul_le_mul_of_nonneg_right hh hg.le]

/-- 两个长度 r 的分支词在同一坐标上取不同指数的次数。 -/
def shiftDefects (a : ℕ → ℕ) (d r : ℕ) : ℕ :=
  ∑ i ∈ range r, if a i = a (d+i) then 0 else 1

/-- 每次错位至多重新开始一次相同前缀。末尾尚未结束的一段也计入。 -/
theorem shift_defect_bound (h : ∀ i, 2 ^ a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    runPotential (x 0) (d+r+1) ≤
      runRatio ^ (shiftDefects a d r + 1) * runPotential (x 0) d := by
  have aux (i t : ℕ) (he : ∀ k < t, a (i+k) = a (d+i+k)) :
      runPotential (x 0) (d+i+t+1) ≤
        runRatio ^ (shiftDefects a d i + 1) * runPotential (x 0) d := by
    induction i generalizing t with
    | zero => simpa [shiftDefects] using equal_word_potential h ho hi hd 0 t he
    | succ i ih =>
      unfold shiftDefects
      rw [sum_range_succ]
      by_cases hp : a i = a (d+i)
      · simp only [hp, ↓reduceIte, Nat.add_zero]
        rw [show d+i.succ+t+1 = d+i+(t+1)+1 by omega]
        apply ih (t+1)
        rintro (_|k) hk
        · simpa using hp
        · simpa only [show i+k.succ = i.succ+k by omega,
            show d+i+k.succ = d+i.succ+k by omega] using he k (by omega)
      · simp only [hp, ↓reduceIte]
        rw [pow_succ',mul_assoc]
        refine (equal_word_potential h ho hi hd _ _ he).trans ?_
        apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one runRatio_gt_one.le)
        simpa [shiftDefects, Nat.add_assoc] using ih 0 (by simp)
  simpa using aux r 0 (by simp)

end FormalDerivativeCollatz
