import FormalDerivativeCollatz.CoupledPairGapCost

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 先清掉真实时刻的二幂分母。以切点为坐标时，输入偏导只留下三幂。 -/
def cutValue (x t : ℕ) : ℤ := 2^t * (shortcut^[t] x : ℤ)

def cutError (x t l : ℕ) : ℤ :=
  cutValue x (t+l) - 3^oddSteps l (shortcut^[t] x) * cutValue x t

theorem cutValue_dvd (x t : ℕ) : (2:ℤ)^t ∣ cutValue x t := dvd_mul_right _ _

theorem cutError_eq (x t l : ℕ) :
    cutError x t l = 2^t * (fineOffset l (shortcut^[t] x) : ℤ) := by
  have hf : (2:ℤ)^l * (shortcut^[l] (shortcut^[t] x) : ℤ) =
      3^oddSteps l (shortcut^[t] x) * (shortcut^[t] x : ℤ) + fineOffset l (shortcut^[t] x) := by
    exact_mod_cast fine_affine l (shortcut^[t] x)
  unfold cutError cutValue
  rw [pow_add,add_comm t l,iterate_add_apply]
  linear_combination (2:ℤ)^t * hf

theorem cutError_size (x t l : ℕ) :
    |cutError x t l| ≤ (2:ℤ)^t * 3^l := by
  have h : fineOffset l (shortcut^[t] x) ≤ (3:ℕ)^l :=
    (Nat.le_add_right _ _).trans (offset_below_odd _ _)
  rw [cutError_eq,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

/-- 只要本段逐位匹配，两个真实加一偏移便相同。段前的累计差任意。 -/
theorem cutError_shared {x y t l : ℕ}
    (hw : ∀ i < l, shortcut^[i+t] x % 2 = shortcut^[i+t] y % 2) :
    oddSteps l (shortcut^[t] x) = oddSteps l (shortcut^[t] y) ∧
      cutError x t l = cutError y t l := by
  have he : ∀ i < l, shortcut^[i] (shortcut^[t] x) % 2 =
      shortcut^[i] (shortcut^[t] y) % 2 := by
    intro i hi
    simpa only [iterate_add_apply] using hw i hi
  obtain ⟨ho,hf⟩ := fine_same_word he
  exact ⟨ho,by rw [cutError_eq,cutError_eq,hf]⟩

/-- 同一非零方向同时出现在左右两端的张成中。 -/
theorem cutValue_crossing {x y t l : ℕ} (hne : shortcut^[t] x ≠ shortcut^[t] y)
    (hw : ∀ i < l, shortcut^[i+t] x % 2 = shortcut^[i+t] y % 2) :
    cutValue x (t+l) - cutValue y (t+l) ≠ 0 ∧
      cutValue x (t+l) - cutValue y (t+l) =
        3^oddSteps l (shortcut^[t] x) * (cutValue x t - cutValue y t) := by
  obtain ⟨ho,hf⟩ := cutError_shared hw
  unfold cutError at hf
  rw [← ho] at hf
  have ht : cutValue x t - cutValue y t ≠ 0 := by
    unfold cutValue
    rw [← mul_sub]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hv : cutValue x (t+l) - cutValue y (t+l) =
      3^oddSteps l (shortcut^[t] x) * (cutValue x t - cutValue y t) := by
    linear_combination hf
  exact ⟨by rw [hv]; exact mul_ne_zero (by positivity) ht,hv⟩

end FormalDerivativeCollatz.Coupling
