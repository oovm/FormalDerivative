import FormalDerivativeSzpiro.EndpointPowers
import FormalDerivativeSzpiro.EndpointTriple

/-! The loss at the exact slope six is unbounded on actual rational
curves. No statement with a positive slope allowance is contradicted. -/
namespace FormalDerivative.Szpiro.Endpoint

theorem triple_unbounded (B : ℝ) :
    ∃ (T : PrimitiveDifference) (u v : ℤ), T.A = u^3 ∧ T.B = v^2 ∧ B < T.excess 6 := by
  let K := Real.exp ((B+6*Real.log 6)/2)
  have hk : 0 < K := Real.exp_pos _
  obtain ⟨n,m,hn,hm,hx,hy⟩ := close_powers hk
  let d := ((2:ℤ)^n-3^m).natAbs
  obtain ⟨hd,T,u,v,ha,hb,hc,hr⟩ := power_triple hn hm
  change 0 < d at hd
  change T.C.natAbs = 108*2^n*3^m*d^4 at hc
  change absRad T.C ≤ 6*d at hr
  have hd' : (d:ℝ) = |(2:ℝ)^n - 3^m| := by
    unfold d
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    push_cast
    rfl
  rw [← hd'] at hx hy
  have h₁ := Real.log_lt_log (by positivity) hx
  have h₂ := Real.log_lt_log (by positivity) hy
  have h₃ : Real.log (absRad T.C) ≤ Real.log (6*(d:ℝ)) :=
    Real.log_le_log (by exact_mod_cast absRad_pos T.C) (by exact_mod_cast hr)
  have h₄ : Real.log T.C.natAbs =
      Real.log 108 + Real.log ((2:ℝ)^n) + Real.log ((3:ℝ)^m) + 4*Real.log d := by
    rw [hc]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_pow (d:ℝ),Nat.cast_ofNat]
  rw [Real.log_mul hk.ne' (by positivity),show Real.log K = _ from Real.log_exp _] at h₁ h₂
  rw [Real.log_mul (by norm_num) (by positivity)] at h₃
  refine ⟨T,u,v,ha,hb,?_⟩
  rw [T.pure_excess ha hb]
  linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 108)]

theorem curve_unbounded (B : ℝ) :
    ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic), B < totalExcess 6 E := by
  obtain ⟨T,_,_,_,_,ht⟩ := triple_unbounded (B + ∑ᶠ p, exceptionalCost 6 p)
  obtain ⟨E,hE,_,hl⟩ := T.lift_le
  exact ⟨E,hE,by linarith [hl 6 le_rfl]⟩

theorem no_uniform_six :
    ¬ ∃ B : ℝ, ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], totalExcess 6 E ≤ B := by
  rintro ⟨B,hB⟩
  obtain ⟨E,hE,h⟩ := curve_unbounded B
  exact h.not_ge (hB E)

end FormalDerivative.Szpiro.Endpoint
