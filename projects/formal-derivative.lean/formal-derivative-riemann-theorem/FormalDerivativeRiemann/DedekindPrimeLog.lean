import FormalDerivativeRiemann.DedekindEulerUniform

/-!
# 从理想形式导子到素理想对数导数
-/

namespace FormalDerivativeRiemann.Dedekind

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction NumberField
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]


open Ideal

theorem inverseProduct_logDeriv {s : ℂ} (hs : 1 < s.re) :
    logDeriv (fun z => ∏' P, inverseFactor K P z) s = -logDeriv (dedekindZeta K) s := by
  have he : (fun z => ∏' P, inverseFactor K P z) =ᶠ[𝓝 s]
      (dedekindZeta K)⁻¹ := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_re).mem_nhds hs] with z hz
    exact (inverse_euler_product K hz).tprod_eq
  have hn := dedekindZeta_ne_zero K hs
  have hd := dedekindZeta_hasDerivAt K hs
  rw [(logDeriv_congr_nhds he).eq_of_nhds, logDeriv_apply, logDeriv_apply,
    (hd.inv hn).deriv, hd.deriv]
  rw [Pi.inv_apply]
  field_simp

/-- 先在有限乘积上用 Leibniz，再以局部一致收敛将对数导数传到极限。 -/
theorem prime_logDeriv_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun P : PrimeIdeal K => logDeriv (inverseFactor K P) s)
      (-logDeriv (dedekindZeta K) s) := by
  obtain ⟨a, ha, hx⟩ := exists_between hs
  have hd (P : PrimeIdeal K) : Differentiable ℂ (inverseFactor K P) :=
    fun z => (inverseFactor_hasDerivAt K P z).differentiableAt
  have hn : (∏' P, inverseFactor K P s) ≠ 0 := by
    change (∏' P : PrimeIdeal K, (1 - idealTerm K s P.val)) ≠ 0
    rw [(inverse_euler_product K hs).tprod_eq]
    exact inv_ne_zero (dedekindZeta_ne_zero K hs)
  rw [← inverseProduct_logDeriv K hs]
  have h := Complex.logDeriv_tendsto (s := {z : ℂ | a < z.re})
    (isOpen_lt continuous_const continuous_re) (x := s) hx (inverseFactor_locally_uniform K ha)
    (Eventually.of_forall fun S => by fun_prop) hn
  refine h.congr fun S => ?_
  exact logDeriv_fun_prod (fun P _ => inverseFactor_ne_zero K (by linarith) P)
    (fun P _ => hd P s)

noncomputable def primePowerTerm (s : ℂ) (P : PrimeIdeal K) (k : ℕ) : ℂ :=
  Complex.log (absNorm P.val) * idealTerm K s P.val ^ (k+1)

theorem primePowerTerm_hasSum {s : ℂ} (hs : 0 < s.re) (P : PrimeIdeal K) :
    HasSum (primePowerTerm K s P) (logDeriv (inverseFactor K P) s) := by
  have h := (hasSum_geometric_of_norm_lt_one (prime_term_norm_lt_one K hs P)).mul_left
    (Complex.log (absNorm P.val) * idealTerm K s P.val)
  rw [logDeriv_apply, (inverseFactor_hasDerivAt K P s).deriv, div_eq_mul_inv]
  refine h.congr_fun fun k => ?_
  simp only [primePowerTerm, pow_succ]
  ring

theorem iterated_primePower_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun P : PrimeIdeal K => ∑' k, primePowerTerm K s P k)
      (LSeries (normWeight K) s / dedekindZeta K s) := by
  rw [normWeight_div_eq_neg_logDeriv K hs]
  simp_rw [(primePowerTerm_hasSum K (s := s) (by linarith) _).tsum_eq]
  exact prime_logDeriv_hasSum K hs

end FormalDerivativeRiemann.Dedekind
