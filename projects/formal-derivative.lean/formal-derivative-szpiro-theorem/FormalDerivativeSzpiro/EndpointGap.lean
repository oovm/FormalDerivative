import FormalDerivativeSzpiro.EndpointUnbounded
import FormalDerivativeSzpiro.BalancedSlack

/-! A single primitive difference defeats all nonzero balanced readings at
the endpoint. Existence of readings is included so failure is not vacuous. -/
namespace FormalDerivative.Szpiro.Endpoint

theorem all_gaps_fail {K : ℝ} (hK : 0 < K) (N : ℕ) :
    ∃ (T : PrimitiveDifference) (u v : ℤ), T.A = u^3 ∧ T.B = v^2 ∧
      N < T.C.natAbs ∧ 2 < T.C.natAbs ∧ Nonempty T.Parts ∧
      (∃ z : ℤ, T.HasGap z ∧ 0 < z) ∧
      ∀ (P : T.Parts) (z : ℤ), T.HasGap z → z ≠ 0 →
        K * P.budget < (absRad T.C : ℝ) * z.natAbs := by
  obtain ⟨T,u,v,ha,hb,ht⟩ :=
    triple_unbounded (max (Real.log K) (Real.log ((N:ℝ)+3)))
  obtain ⟨hK',hN⟩ := max_lt_iff.mp ht
  have hc : 0 < (T.C.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr T.hc
  have hr : 0 < (absRad T.C : ℝ) := by exact_mod_cast absRad_pos T.C
  have hlarge : N+3 < T.C.natAbs := by
    rw [T.pure_excess ha hb] at hN
    have hlog : 0 ≤ Real.log (absRad T.C) :=
      Real.log_nonneg (by exact_mod_cast absRad_pos T.C)
    have h : (N:ℝ)+3 < T.C.natAbs :=
      (Real.log_lt_log_iff (by positivity) hc).mp (by linarith)
    exact_mod_cast h
  obtain ⟨z,hz,hpos,_⟩ := T.gap_nonzero (by omega)
  refine ⟨T,u,v,ha,hb,by omega,by omega,T.parts_exist,⟨z,hz,hpos⟩,?_⟩
  intro P w hw hw0
  have hq : 0 < (P.budget : ℝ) := by exact_mod_cast P.budget_pos
  have hw' : 0 < (w.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hw0
  rw [P.excess_six] at hK'
  rw [← Real.log_lt_log_iff (mul_pos hK hq) (mul_pos hr hw'),
    Real.log_mul hK.ne' hq.ne',Real.log_mul hr.ne' hw'.ne']
  linarith [T.gap_log_lower hw hw0]

/-- Constants for positive allowances cannot stay bounded as the allowance
goes to zero, even when a fresh derivative can be selected each time. -/
theorem no_shared_constant (B : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : PrimitiveDifference, 2 < T.C.natAbs ∧
      (∃ z : ℤ, T.HasGap z ∧ 0 < z) ∧ ∃ P : T.Parts,
        ∀ d : ℝ, 0 < d → d ≤ δ → ∀ z : ℤ, T.HasGap z → z ≠ 0 →
          (1+d)*Real.log P.budget + B < Real.log (absRad T.C) + Real.log z.natAbs := by
  obtain ⟨T,_,_,_,_,_,hc,⟨P⟩,hex,h⟩ := all_gaps_fail (Real.exp_pos (B+1)) 2
  have hq : 0 < (P.budget : ℝ) := by exact_mod_cast P.budget_pos
  have hl : 0 ≤ Real.log P.budget := Real.log_nonneg (by exact_mod_cast P.budget_pos)
  refine ⟨1/(1+Real.log P.budget),by positivity,T,hc,hex,P,?_⟩
  intro d hd hd' z hz h0
  have hs := (le_div_iff₀ (by positivity : 0 < 1+Real.log P.budget)).mp hd'
  have hu := Real.log_lt_log (mul_pos (Real.exp_pos _) hq) (h P z hz h0)
  have hr : (absRad T.C : ℝ) ≠ 0 := by exact_mod_cast (absRad_pos T.C).ne'
  have hw : (z.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr h0
  rw [Real.log_mul (Real.exp_pos _).ne' hq.ne',Real.log_exp,
    Real.log_mul hr hw] at hu
  linarith

end FormalDerivative.Szpiro.Endpoint
