import FormalDerivativeSzpiro.MarkedPointForward

/-! Choose both integer bounds before the prime. A fixed strict
radius margin absorbs the remainder of every coordinate at once. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Filter

def pointBudget (r H T d m : ℕ) (C ρ l : ℝ) : Prop :=
  (d:ℝ) ≤ C*T ∧ d+(m+1) ≤ H*(m+1) ∧
  ∀ q D R L : ℕ, 0 < q → (D:ℝ) ≤ C*T*q → ρ*T*q ≤ (R:ℝ)+1 → (L:ℝ) ≤ l*T*q →
    D < (d+1)*q ∧ L + (q*m + r*(q-1)) ≤ R

theorem point_scale_budget (r A : ℕ) {C ρ l μ : ℝ}
    (hc : 0 ≤ C) (hμ : 0 ≤ μ) (hA : C ≤ A*μ) (hgap : l+μ < ρ) :
    ∀ᶠ T : ℕ in atTop, pointBudget r (A+1) T ⌊C*T⌋₊ ⌊μ*T⌋₊ C ρ l := by
  have hp : 0 < ρ-l-μ := by linarith
  obtain ⟨t,ht⟩ := exists_nat_gt (r/(ρ-l-μ))
  filter_upwards [eventually_ge_atTop t] with T hT
  have hrt := (div_lt_iff₀ hp).mp (ht.trans_le (Nat.cast_le.mpr hT))
  let d := ⌊C*T⌋₊
  let m := ⌊μ*T⌋₊
  have hd : (d:ℝ) ≤ C*T := Nat.floor_le (by positivity)
  have hm : (m:ℝ) ≤ μ*T := Nat.floor_le (by positivity)
  have hdm : d ≤ A*(m+1) := by
    have he : (d:ℝ) ≤ A*((m:ℝ)+1) := calc
      _ ≤ C*T := hd
      _ ≤ (A:ℝ)*μ*T := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
      _ ≤ (A:ℝ)*((m:ℝ)+1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (Nat.cast_nonneg _)
    exact_mod_cast he
  refine ⟨hd,?_,?_⟩
  · rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right hdm _
  intro q D R L hq hD hR hL
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  constructor
  · have he : (D:ℝ) < ((d:ℝ)+1)*q :=
      hD.trans_lt (mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hq')
    exact_mod_cast he
  · have hbound : l*T + (m:ℝ) + r < ρ*T := by linarith only [hm,hrt]
    have he : (L:ℝ) + ((q:ℝ)*m + (r:ℝ)*q) < (R:ℝ)+1 := by
      linarith only [hL,hR,mul_lt_mul_of_pos_right hbound hq']
    have he' : L + (q*m+r*q) < R+1 := by exact_mod_cast he
    exact (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_left r (Nat.sub_le q 1)) _) _).trans (Nat.le_of_lt_succ he')

end FormalDerivative.Szpiro.FieldProfile.Line
