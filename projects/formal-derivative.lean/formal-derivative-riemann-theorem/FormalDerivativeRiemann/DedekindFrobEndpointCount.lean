import FormalDerivativeRiemann.DedekindFrobEndpointSupport

/-! Convert supporting mass to a count of distinct, positive-weight primes.
Every such prime is itself a large endpoint for the same cyclic weight. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Asymptotics

variable {L : Type*} [Field L] [NumberField L]

theorem supportingEndpoints_bound (g : L ≃ₐ[ℚ] L) {q A : ℝ} {p : ℕ}
    (hq : 1 < q) (hp : 0 < p) (ha : 0 ≤ A) :
    (primeEndpointSum g q p - A) * p ≤
      (supportingEndpoints g q A p).card * (q * Real.log p) := by
  apply (mul_le_mul_of_nonneg_right (supportingEndpoints_mass g hq hp ha)
    (Nat.cast_nonneg p)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ _k ∈ supportingEndpoints g q A p, q * Real.log p := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hpr,hl,hu,_,hw⟩ := mem_supportingEndpoints hq hp hk
      have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr hpr.pos
      refine (mul_le_mul_of_nonneg_left hl.le hw.le).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (((le_div_iff₀ hk0).mp (generatorLogWeight_mem g hpr).2).trans
          (Real.log_le_log hk0 (Nat.cast_le.mpr hu))) (zero_lt_one.trans hq).le
    _ = _ := by rw [sum_const,nsmul_eq_mul]

variable {P : ℚ[X]} {g : P.Gal} {q α b : ℝ} {p : ℕ}

noncomputable def halfExcessEndpoints (P : ℚ[X]) (g : P.Gal) (q α : ℝ) (p : ℕ) : Finset ℕ :=
  supportingEndpoints g q (Real.log q / Fintype.card P.Gal + (p:ℝ)^(-α)/2) p

theorem endpointExcess.many (h : endpointExcess P g q α p) (hq : 1 < q) :
    (p:ℝ)^(1-α) < (halfExcessEndpoints P g q α p).card * (2*q*Real.log p) := by
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr h.1.pos
  have hlog := Real.log_pos hq
  have H := supportingEndpoints_bound g hq h.1.pos
    (A := Real.log q / Fintype.card P.Gal + (p:ℝ)^(-α)/2) (by positivity)
  rw [show 1-α = -α + 1 by ring,Real.rpow_add hp,Real.rpow_one]
  unfold halfExcessEndpoints
  linarith only [H,mul_lt_mul_of_pos_right h.2 hp]

theorem endpointExcess.many_power (hq : 1 < q) (hb : b < 1-α) :
    ∀ᶠ p : ℕ in atTop, ∀ g : P.Gal, endpointExcess P g q α p →
      (p:ℝ)^b < (halfExcessEndpoints P g q α p).card := by
  have h := ((isLittleO_log_rpow_atTop (sub_pos.mpr hb)).const_mul_left (2*q)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.bound (by norm_num : (0:ℝ) < 1)] with p ht
  intro g hex
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr hex.1.pos
  have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast hex.1.one_lt)
  have hq' := zero_lt_one.trans hq
  change ‖2*q*Real.log p‖ ≤ 1 * ‖(p:ℝ)^(1-α-b)‖ at ht
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),one_mul] at ht
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2*q*Real.log p)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  rw [← Real.rpow_add hp,add_sub_cancel]
  exact hex.many hq

end FormalDerivativeRiemann.Dedekind
