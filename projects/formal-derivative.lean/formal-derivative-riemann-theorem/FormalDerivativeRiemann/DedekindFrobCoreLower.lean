import FormalDerivativeRiemann.DedekindFrobStretchCore

/-! A single prime set survives the full range of dilations and still beats the original untrimmed logarithmic main term. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def coreMass (L : Type*) [Field L] [NumberField L] (g : L ≃ₐ[ℚ] L)
    (n : ℕ) (a : ℝ) (x y : ℕ) : ℝ :=
  ∑ p ∈ stretchCore n a x y, placePrimeMass L g p * Real.log p * ((p:ℝ)-1)/(p:ℝ)^2

theorem coreMass_lower (g : K ≃ₐ[ℚ] K) {n x y : ℕ} {a b D : ℝ} (hn : 2 ≤ n)
    (hx : n ≤ 6*x) (hx' : x ≤ 2*n) (hxy : x + ⌊(n:ℝ)^a⌋₊ < y) (hab : a ≤ b)
    (hd : 1 ≤ D)
    (h : ∀ u ∈ Icc x (x+⌊(n:ℝ)^a⌋₊), D * (n:ℝ)^(b-1) < placeBand K g y - placeBand K g u) :
    (Real.log y - Real.log x) / Module.finrank ℚ K + D * (n:ℝ)^(b-1) / 2 <
      coreMass K g n a x y := by
  let T := 1 + (n:ℝ)^(a-1)/2
  let u := ⌊T*x⌋₊
  have ht : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hu : u ∈ Icc x (x+⌊(n:ℝ)^a⌋₊) :=
    floor_stretch_mem (by omega) hx' ht le_rfl
  obtain ⟨hxu,huy⟩ := mem_Icc.mp hu
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp' : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hl : Real.log u - Real.log x ≤ (n:ℝ)^(b-1)/2 := by
    have h₁ := Real.log_le_log (hp'.trans_le (Nat.cast_le.mpr hxu))
      (Nat.floor_le (mul_nonneg ht'.le hp'.le))
    rw [Real.log_mul ht'.ne' hp'.ne'] at h₁
    have h₂ := Real.log_le_sub_one_of_pos ht'
    have h₃ := Real.rpow_le_rpow_of_exponent_le hp (sub_le_sub_right hab 1)
    unfold T at h₂ h₁
    linarith only [h₁,h₂,h₃]
  have hk : 1 ≤ (Module.finrank ℚ K:ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have hcost := (div_le_div_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ)
    (Module.finrank ℚ K))).trans (div_le_self (by positivity) hk)
  have he := le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hp) (b-1)) hd
  change _ < stretchedMass K g 1 u y
  rw [stretchedMass_diff g zero_le_one (huy.trans hxy.le), one_mul,one_mul,
    Nat.floor_natCast,Nat.floor_natCast]
  rw [sub_div] at hcost
  rw [sub_div,sub_div]
  linarith only [h u hu,hcost,he]

end FormalDerivativeRiemann.Dedekind
