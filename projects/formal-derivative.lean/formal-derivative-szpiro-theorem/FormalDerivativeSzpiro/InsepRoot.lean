import FormalDerivativeSzpiro.InsepDivisor

/-! Descend the twist as well as the j-invariant. -/
namespace FormalDerivative.Szpiro.Insep
open WeierstrassCurve
open scoped Polynomial RatFunc nonZeroDivisors IntermediateField.algebraAdjoinAdjoin
open Polynomial FunctionField

variable {K : Type*} [Field K]

theorem root_model {q : ℕ} (ho : Odd q) (φ : K →+* K)
    (hφ : ∀ x : K, φ x = x^q) (h12 : (12:K) ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] {j₀ : K} (hj : E.j = j₀^q)
    (hz : j₀ ≠ 0) (hz' : j₀ ≠ 1728) :
    ∃ (C : VariableChange K) (a b : K), a ≠ 0 ∧ b ≠ 0 ∧ a^3-b^2 ≠ 0 ∧
      1728*a^3 = j₀*(a^3-b^2) ∧ C • E = mordellModel (a^q) (b^q) := by
  obtain ⟨C,u,v,he⟩ := short_equation E h12
  have hn := (C • E).isUnit_Δ.ne_zero
  rw [he,mordellModel_discriminant] at hn
  have hw := right_ne_zero_of_mul hn
  have hj' : j₀^q * (u^3-v^2) = 1728*u^3 := by
    have htj : (C • E).j = E.j := by rw [variableChange_j]
    rw [← hj,← htj,j_eq,he,mordellModel_discriminant,mordellModel_c₄]
    field_simp
    ring
  let t := j₀/(j₀-1728)
  have ht : t ≠ 0 := div_ne_zero hz (sub_ne_zero.mpr hz')
  have hq : t^q = j₀^q/(j₀^q-1728) := by
    rw [← hφ t]
    unfold t
    rw [map_div₀,map_sub,map_ofNat,hφ]
  have hden : j₀^q-1728 ≠ 0 := by
    rw [← hφ j₀,← map_ofNat φ 1728,← map_sub]
    exact (map_ne_zero φ).mpr (sub_ne_zero.mpr hz')
  have hu : u ≠ 0 := by
    intro h
    exact mul_ne_zero (pow_ne_zero q hz) hw (by rw [hj',h]; simp)
  have hv : v ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0),sub_zero] at hj'
    exact mul_ne_zero hden (pow_ne_zero 3 hu) (by linear_combination hj')
  have heq : t^q = u^3/v^2 := by
    rw [hq,div_eq_div_iff hden (pow_ne_zero 2 hv)]
    linear_combination -hj'
  let r := v/u
  have hr : r ≠ 0 := div_ne_zero hv hu
  have h₁ : t^q*r^2 = u := by rw [heq]; unfold r; field_simp
  have h₂ : t^q*r^3 = v := by rw [heq]; unfold r; field_simp
  let a := t*r^2
  let b := t*r^3
  have ha : a ≠ 0 := mul_ne_zero ht (pow_ne_zero _ hr)
  have hb : b ≠ 0 := mul_ne_zero ht (pow_ne_zero _ hr)
  have hid : 1728*a^3 = j₀*(a^3-b^2) := by
    have hx := sub_ne_zero.mpr hz'
    unfold a b t
    field_simp
    ring
  have hw₀ : a^3-b^2 ≠ 0 := by
    intro h
    have h1728 : (1728:K) ≠ 0 := by
      rw [show (1728:K) = 12^3 by norm_num]
      exact pow_ne_zero _ h12
    exact mul_ne_zero h1728 (pow_ne_zero 3 ha) (by rw [hid,h,mul_zero])
  obtain ⟨k,hk⟩ := ho
  let s := Units.mk0 (r^k) (pow_ne_zero k hr)
  let B : VariableChange K := ⟨s⁻¹,0,0,0⟩
  refine ⟨B*C,a,b,ha,hb,hw₀,hid,?_⟩
  rw [mul_smul,he]
  unfold B
  rw [scale_mordell,inv_inv]
  change mordellModel ((r^k)^4*u) ((r^k)^6*v) = _
  have hA : a^q = (r^k)^4*u := by
    unfold a
    rw [mul_pow,← h₁,hk]
    ring
  have hB : b^q = (r^k)^6*v := by
    unfold b
    rw [mul_pow,← h₂,hk]
    ring
  rw [hA,hB]

end FormalDerivative.Szpiro.Insep
