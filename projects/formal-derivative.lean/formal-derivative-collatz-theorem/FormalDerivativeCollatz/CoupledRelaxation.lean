import FormalDerivativeCollatz.CoupledUpper

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

theorem level_second (s : Gap) :
    ((left s).1:ℝ)^2 + ((right s).1:ℝ)^2 ≤ 2*((s.1:ℝ)^2+1) := by
  obtain ⟨d,e⟩ := s
  by_cases h : e%2 = 0
  · simp only [left,right,h,ite_true]; linarith
  cases d <;> simp only [left,right,h,ite_false,Nat.cast_zero,Nat.cast_succ] <;> linarith

theorem level_sqrt (s : Gap) (j : ℕ) :
    Real.sqrt (((left s).1:ℝ)^2 + j) + Real.sqrt (((right s).1:ℝ)^2 + j) ≤
      2*Real.sqrt ((s.1:ℝ)^2 + ↑(j+1:ℕ)) := by
  set a := ((left s).1:ℝ)^2 + j
  set b := ((right s).1:ℝ)^2 + j
  set c := (s.1:ℝ)^2 + ↑(j+1:ℕ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have h : a+b ≤ 2*c := by
    unfold a b c
    rw [Nat.cast_succ]
    linarith only [level_second s]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [h,sq_nonneg (Real.sqrt a - Real.sqrt b),
    Real.sq_sqrt ha, Real.sq_sqrt hb,Real.sq_sqrt hc]

/-- Allow j initial binary digits to contract an arbitrarily large offset.
The two odd counts share their digits; no independence assumption is used. -/
theorem offset_relaxation {U : Gap → ℝ} {B : ℝ} (hu : Reserve U)
    (hB : ∀ s, U s ≤ 13*s.1 + weight s + B) (j k : ℕ) (s : Gap) :
    Real.sqrt k * survival (j+k) s ≤ 136 *
      (13*Real.sqrt ((s.1:ℝ)^2 + j) + (49/50:ℝ)^j*(weight s-100) + 100 + B) := by
  induction j generalizing s with
  | zero =>
    rw [zero_add,Nat.cast_zero,add_zero,Real.sqrt_sq (Nat.cast_nonneg _),pow_zero]
    linarith only [survival_upper hu k s,hB s]
  | succ j ih =>
    have hs : scale s.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hw : weight (left s) + weight (right s) - 200 ≤ 2*(49/50)*(weight s-100) := by
      linarith only [weight_drift s,hs]
    rw [Nat.succ_add,survival,pow_succ (49/50:ℝ) j]
    linarith only [ih (left s),ih (right s),level_sqrt s j,
      mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (49/50:ℝ)^j)]

theorem small_after_digits {h r : ℕ} (hh : h ≤ 2^r) :
    (49/50:ℝ)^(50*r)*(weight (0,h)-100) ≤ 1 := by
  have hw : weight (0,h) = Real.sqrt h := by simp [weight,size,scale]
  have hb : Real.sqrt h ≤ (2:ℝ)^r := by
    refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
    exact (show (h:ℝ) ≤ 2^r by exact_mod_cast hh).trans
      (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  rw [hw,pow_mul]
  have hm := mul_le_mul_of_nonneg_left ((sub_le_self (Real.sqrt h) (by norm_num : (0:ℝ) ≤ 100)).trans hb)
    (by positivity : 0 ≤ ((49/50:ℝ)^50)^r)
  refine hm.trans ?_
  rw [← mul_pow]
  exact pow_le_one₀ (by positivity) (by norm_num)

end

end FormalDerivativeCollatz.Coupling
