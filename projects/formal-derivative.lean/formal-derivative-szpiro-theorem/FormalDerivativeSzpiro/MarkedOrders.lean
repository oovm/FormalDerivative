import FormalDerivativeSzpiro.FieldSixthBound

/-! A single contact of the three marked points controls the residual
sixth-power cost of the very same Mordell difference. -/
namespace FormalDerivative.Szpiro.FieldProfile
open NumberField
open scoped Classical WithZero

variable {K : Type*} [Field K] [NumberField K]

/-- After subtracting the common order m, the two input orders have
weights 2 and 3. Their weighted sum is congruent to m modulo six. -/
theorem marked_orders (i j k : ℤ) (hk : min (3*i) (2*j) ≤ k)
    {L : ℝ} (hL : 6 ≤ L) :
    let m := min (3*i) (2*j)
    let d := k - 6*(m/6)
    (d:ℝ) - L * (if d = 0 then 0 else 1) +
      L * (if 3*i = 2*j ∧ 3*i = k then 0 else 1) ≤
      ((k-m:ℤ):ℝ) + L/3 * ((3*i-m:ℤ):ℝ) + L/2 * ((2*j-m:ℤ):ℝ) := by
  dsimp only
  set m := min (3*i) (2*j)
  have hn : 0 ≤ 2*(3*i-m)+3*(2*j-m) := by omega
  have hc : 0 ≤ L := by linarith
  have hs : ((m % 6:ℤ):ℝ) ≤ 2*((3*i-m:ℤ):ℝ)+3*((2*j-m:ℤ):ℝ) := by
    exact_mod_cast (show m % 6 ≤ 2*(3*i-m)+3*(2*j-m) by omega)
  have he : ((k-6*(m/6):ℤ):ℝ) = ((k-m:ℤ):ℝ) + ((m%6:ℤ):ℝ) := by
    exact_mod_cast (show k-6*(m/6) = k-m+m%6 by omega)
  have hw : (0:ℝ) ≤ 2*((3*i-m:ℤ):ℝ)+3*((2*j-m:ℤ):ℝ) := by exact_mod_cast hn
  have hmul := mul_nonneg (sub_nonneg.mpr hL) hw
  split_ifs with hd ht
  · linarith
  · have h6 : (6:ℝ) ≤ 2*((3*i-m:ℤ):ℝ)+3*((2*j-m:ℤ):ℝ) := by
      exact_mod_cast (show 6 ≤ 2*(3*i-m)+3*(2*j-m) by omega)
    have hz : m%6 = 0 := by omega
    rw [hz,Int.cast_zero] at he
    linarith [mul_le_mul_of_nonneg_left h6 hc]
  · linarith
  · linarith

namespace Pair
variable (x : Pair K)

noncomputable def contact (P : Place K) : ℝ :=
  if 3*ord P x.u = 2*ord P x.v ∧ 3*ord P x.u = ord P (x.u^3-x.v^2)
    then 0 else weight P

noncomputable def mass (y : K) (P : Place K) : ℝ :=
  ((ord P y - common P x.u x.v : ℤ) : ℝ) * weight P

theorem marked_local (P : Place K) {L : ℝ} (hL : 6 ≤ L) :
    sixthTerm L x.u x.v P + L * x.contact P ≤
      x.mass (x.u^3-x.v^2) P + L/3 * x.mass (x.u^3) P + L/2 * x.mass (x.v^2) P := by
  have hn := normalized_j_pole (P.valuation K) (ord_spec P x.hu)
    (ord_spec P x.hv) (ord_spec P x.hw)
  have hk : min (3*ord P x.u) (2*ord P x.v) ≤ ord P (x.u^3-x.v^2) := by
    have := (le_max_left _ _).trans hn.le
    omega
  have h := mul_le_mul_of_nonneg_right (marked_orders _ _ _ hk hL) (weight_nonneg P)
  simp only [mass,sixthTerm,sixthOrder,contact,common,ord_pow P x.hu,ord_pow P x.hv,
    Nat.cast_ofNat,add_mul,mul_assoc,ite_mul,zero_mul,one_mul] at h ⊢
  exact h

end Pair
end FormalDerivative.Szpiro.FieldProfile
