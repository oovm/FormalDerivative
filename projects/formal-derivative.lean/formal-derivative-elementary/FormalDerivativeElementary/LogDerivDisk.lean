import FormalDerivativeElementary.LogDerivMajorant

/-!
# 从原点的形式递推到整个解析圆盘的无零点性
-/

namespace FormalDerivativeElementary

open Complex Filter Topology Finset
open scoped ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 800000

private noncomputable def jetTerm (f : ℂ → ℂ) (z : ℂ) (n : ℕ) : ℂ :=
  (n.factorial:ℂ)⁻¹ * (z^n * iteratedDeriv n f 0)

private theorem jet_sum {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    {z : ℂ} (hz : z ∈ Metric.ball (0:ℂ) R) : HasSum (jetTerm f z) (f z) := by
  simpa only [jetTerm, sub_zero, smul_eq_mul] using! Complex.hasSum_taylorSeries_on_ball hf hz

private theorem jet_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (z : ℂ) (n : ℕ) :
    ∑ i ∈ range (n+1), jetTerm f z i * jetTerm g z (n-i) = jetTerm (f*g) z n := by
  unfold jetTerm
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.mul_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (n.choose i : ℂ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have ha : (n.factorial : ℂ) ≠ 0 := by positivity
  have hb : (i.factorial : ℂ) ≠ 0 := by positivity
  have hc : ((n-i).factorial : ℂ) ≠ 0 := by positivity
  rw [show z^n = z^i * z^(n-i) by rw [← pow_add, Nat.add_sub_of_le h]]
  field_simp
  rw [← he]
  ring

theorem nonzero_of_log_readings {f A : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hf₀ : f 0 = 1)
    (ha : AnalyticAt ℂ A 0) (he : deriv f =ᶠ[𝓝 0] A * f)
    (hp : ∀ n, 0 ≤ iteratedDeriv n A 0)
    {z : ℂ} (hz : ‖z‖ < R) : f z ≠ 0 := by
  have hR := (norm_nonneg _).trans_lt hz
  have h₀ := hf.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self hR)
  have hn : f 0 ≠ 0 := by simp [hf₀]
  have hid : f * f⁻¹ =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [h₀.continuousAt.eventually_ne hn] with w hw
    exact mul_inv_cancel₀ hw
  have hz' : z ∈ Metric.ball (0:ℂ) R := by simpa [Metric.mem_ball]
  have hsum := jet_sum hf hz'
  have hi : Summable (jetTerm f⁻¹ z) := by
    apply Summable.of_norm_bounded hsum.summable.norm
    intro n
    have hd := inv_iteratedDeriv_majorant h₀ hf₀ ha he hp n
    have hle : ‖iteratedDeriv n f⁻¹ 0‖ ≤ ‖iteratedDeriv n f 0‖ :=
      (show ‖iteratedDeriv n f⁻¹ 0‖ ≤ (iteratedDeriv n f 0).re from
        (Complex.le_def.mp hd).1).trans (re_le_norm _)
    simp only [jetTerm, norm_mul]
    gcongr
  have hh : f z * ∑' n, jetTerm f⁻¹ z n = 1 := by
    rw [← hsum.tsum_eq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
      hsum.summable.norm hi.norm]
    refine (tsum_congr ?_).trans (jet_sum (f := fun _ => 1) (by fun_prop) hz').tsum_eq
    intro n
    rw [jet_mul h₀ (h₀.inv hn), jetTerm, hid.iteratedDeriv_eq n]
    rfl
  exact left_ne_zero_of_mul_eq_one hh

end FormalDerivativeElementary
