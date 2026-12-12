import FormalDerivativeRiemann.PowerSumRootBound
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# 固定对应上的逐阶消失与偶数层点数

取 Q = m²。每次沿固定对应多消去一阶，只扣这一层限制映射的秩；
层与层之间不要求条件独立。此处证明维数预算和两种对应的合并，
不预设每条曲线都已构造出相应的限制映射。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

set_option autoImplicit false

/-- 对应两投影的次数都是 e；c 吸收各分量数和固定自交带来的线性损失。 -/
def jetStepCost (m e b g c : ℕ) : ℕ :=
  e * (m^2 + m*e + b + g) + c*m

private theorem jet_budget {m e b g c : ℕ} (hb : e^2 + c < b)
    (hm : e * (b + 2*g) + g*b < m) :
    m * jetStepCost m e b g c + g * (m*e + b) < m^2 * (m*e + b) := by
  have hpos : 0 < m := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left hm hpos
  have h₂ := Nat.mul_le_mul_left (m^2) (show e^2 + c + 1 ≤ b by omega)
  have h₃ := Nat.mul_le_mul_right (g*b) (show 1 ≤ m by omega)
  unfold jetStepCost
  nlinarith only [h₁, h₂, h₃]

/-- V j 为沿同一对应至少消失 j 阶的截面。起始下界写成无截断的自然数式。
即使各阶限制映射均不满射，扣掉它们的秩上界后仍有非零截面。 -/
theorem exists_nonzero_of_jet_filtration {k E : Type*} [Field k] [AddCommGroup E]
    [Module k E] (V : ℕ → Submodule k E) {m e b g c : ℕ}
    (hb : e^2 + c < b) (hm : e * (b + 2*g) + g*b < m)
    (hzero : m^2 * (m*e + b) ≤ Module.finrank k (V 0) + g * (m*e + b))
    (hstep : ∀ j < m, Module.finrank k (V j) ≤
      Module.finrank k (V (j+1)) + jetStepCost m e b g c) :
    ∃ s : E, s ∈ V m ∧ s ≠ 0 := by
  have h (i : ℕ) (hi : i ≤ m) :
      Module.finrank k (V 0) ≤ Module.finrank k (V i) + i * jetStepCost m e b g c := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h' := ih (by omega)
      have h'' := hstep i hi
      rw [Nat.succ_mul]
      omega
  have hgap := jet_budget hb hm
  have hlast := h m le_rfl
  have hp : 0 < Module.finrank k (V m) := by omega
  by_contra! hz
  have hbot : V m = ⊥ := eq_bot_iff.mpr fun s hs => (show s = 0 from hz s hs)
  rw [hbot] at hp
  simp at hp

/-- 将非零限制的零因子次数与极点预算比较。I 为该对应与 Frobenius 图的交数。 -/
theorem graph_intersection_le_of_multiplicity {I m e b g : ℕ}
    (hm : 0 < m) (hdeg : m * I ≤ (m^2 - 1) + m^2 * (m*e + b + g)) :
    I ≤ e * m^2 + (b + g + 1) * m := by
  apply Nat.le_of_mul_le_mul_left _ hm
  calc
    _ ≤ m^2 + m^2 * (m*e + b + g) := hdeg.trans (Nat.add_le_add_right (Nat.sub_le _ _) _)
    _ = _ := by ring

/-- 同一可分投影次数为 e+1；固定点和剩余交数合计 (e+1)(Q+1)。
两个单侧上界给出双侧估计，保留分歧点的交重数。 -/
theorem point_error_of_residual_intersection {N R e m C : ℕ}
    (htotal : N + R = (e+1) * (m^2 + 1))
    (hdiag : N ≤ m^2 + C*m) (hres : R ≤ e*m^2 + C*m) :
    |(N : ℝ) - ((m : ℝ)^2 + 1)| ≤ (C : ℝ)*m := by
  have hl : m^2 + 1 ≤ N + C*m := by nlinarith
  have hl' : (m : ℝ)^2 + 1 ≤ N + (C : ℝ)*m := by exact_mod_cast hl
  have hu' : (N : ℝ) ≤ (m : ℝ)^2 + (C : ℝ)*m := by exact_mod_cast hdiag
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- 形式反模型 q=8、逆根 2 和 4，即使只看偶数层也超出每个固定常数的预算。 -/
theorem mock_eight_even_error_gt {C k : ℕ} (h : C < 2^k) :
    C * 8^k < 2^(2*k) + 4^(2*k) := by
  calc
    _ < 2^k * 8^k := Nat.mul_lt_mul_of_pos_right h (by positivity)
    _ = 4^(2*k) := by rw [← mul_pow, pow_mul]; norm_num
    _ ≤ _ := Nat.le_add_left _ _

end FormalDerivativeRiemann.GeneralFunctionField
