import FormalDerivativeSzpiro.SlackWitness

/-! Dependence of a uniform constant on the positive slope allowance. -/
namespace FormalDerivative.Szpiro.Endpoint

noncomputable def loss : ℝ := 6 * Real.log 150 + Real.log 18

/-- For each allowance the same witness also works for all smaller ones. -/
theorem triple_slack_lower {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ (T : PrimitiveDifference) (u v : ℤ), T.A = u^3 ∧ T.B = v^2 ∧ 2 < T.C.natAbs ∧
      ∀ η : ℝ, η ≤ ε → 6 * Real.log (1/ε) - loss < T.excess (6+η) := by
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((le_div_iff₀ he).mpr (by simpa using he1) :
    (1:ℝ) ≤ 1/ε) (by norm_num : (1:ℝ) < 5)
  obtain ⟨T,u,v,d,ha,hb,hc,hd,hs,hr,hsize⟩ := slack_witness k
  have hR : 0 < (absRad T.C : ℝ) := by exact_mod_cast absRad_pos T.C
  have hq : ε * (5:ℝ)^k ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ he).mp hk
  have h₁ := Real.log_le_log (by positivity : (0:ℝ) < (d:ℝ)^6)
    (show (d:ℝ)^6 ≤ T.C.natAbs by exact_mod_cast hs)
  have h₂ := Real.log_le_log (by positivity : (0:ℝ) < (5:ℝ)^k * absRad T.C)
    (show (5:ℝ)^k * absRad T.C ≤ 30*(d:ℝ) by exact_mod_cast hr)
  have h₃ := Real.log_le_log hR
    (show (absRad T.C:ℝ) ≤ 6*(3:ℝ)^(5^k) by exact_mod_cast hsize)
  have h₄ := Real.log_lt_log (by positivity) hk'
  rw [Real.log_pow,Nat.cast_ofNat] at h₁
  rw [Real.log_mul (by positivity) hR.ne',Real.log_mul (by norm_num) (by positivity)] at h₂
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h₃
  push_cast at h₃
  rw [pow_succ,Real.log_mul (by positivity) (by norm_num)] at h₄
  have hpen : ε * Real.log (absRad T.C) ≤ Real.log 6 + Real.log 3 := by
    apply (mul_le_mul_of_nonneg_left h₃ he.le).trans
    rw [mul_add,← mul_assoc]
    exact add_le_add (mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) he1)
      (mul_le_of_le_one_left (Real.log_nonneg (by norm_num)) hq)
  refine ⟨T,u,v,ha,hb,hc,?_⟩
  intro η hη
  apply lt_of_lt_of_le _ (T.excess_antitone (show 6+η ≤ 6+ε by linarith))
  rw [T.pure_excess ha hb,loss,show (150:ℝ) = 5*30 by norm_num,
    Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (30:ℝ) ≠ 0),
    show (18:ℝ) = 6*3 by norm_num,Real.log_mul (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0)]
  linarith

/-- The same elliptic curve works across the whole interval. The fixed
error at 2 and 3 is bounded at slope seven. -/
theorem curve_slack_lower {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      6 * Real.log (1/ε) - (loss + ∑ᶠ p, exceptionalCost 7 p) < totalExcess (6+η) E := by
  obtain ⟨T,_,_,_,_,_,ht⟩ := triple_slack_lower he he1
  obtain ⟨E,hE,_,hl⟩ := T.lift_le
  refine ⟨E,hE,?_⟩
  intro η hη hη'
  have hc : (∑ᶠ p, exceptionalCost (6+η) p) ≤ ∑ᶠ p, exceptionalCost 7 p := by
    apply finsum_le_finsum (cost_finite _) (cost_finite _)
    intro p
    unfold exceptionalCost
    split
    · exact mul_le_mul_of_nonneg_right (by linarith) (log_prime_nonneg p)
    · exact le_rfl
  linarith [ht η hη',hl (6+η) (by linarith)]

end FormalDerivative.Szpiro.Endpoint
