import FormalDerivativeSzpiro.FactorBudget

/-! A discrete first difference on the same primitive triple. -/
namespace FormalDerivative.Szpiro.PrimitiveDifference

private theorem cube_step {u v : ℕ} (h : u < v) :
    u^3 + v^2 ≤ v^3 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show u+1 ≤ v from h)
  rw [hk]
  nlinarith [Nat.zero_le (u^2*k), Nat.zero_le (u*k^2), Nat.zero_le (k^3),
    Nat.zero_le (u*k), Nat.zero_le (k^2)]

/-- Two distinct weighted cubes within b of c force a c² ≤ 18 b³.
No bound on the prime support or the number of digits is used. -/
theorem weighted_cube_gap {a b c x z : ℕ} (hx : 0 < x) (hne : x ≠ z)
    (h₁ : a*x^3 ≤ c+b) (h₂ : c ≤ a*x^3+b)
    (h₃ : a*z^3 ≤ c+b) (h₄ : c ≤ a*z^3+b) :
    a*c^2 ≤ 18*b^3 := by
  have h : a*x^2 ≤ 2*b := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hstep := Nat.mul_le_mul_left a (cube_step h)
      have hsq := Nat.mul_le_mul_left a (Nat.pow_le_pow_left h.le 2)
      rw [mul_add] at hstep
      omega
    · have hstep := Nat.mul_le_mul_left a (cube_step h)
      rw [mul_add] at hstep
      omega
  have hc : c ≤ 3*b*x := by
    have hbx := Nat.mul_le_mul_left b (show 1 ≤ x from hx)
    nlinarith [Nat.mul_le_mul_right x h]
  calc
    a*c^2 ≤ a*(3*b*x)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _)
    _ = 9*b^2*(a*x^2) := by ring
    _ ≤ 9*b^2*(2*b) := Nat.mul_le_mul_left _ h
    _ = 18*b^3 := by ring

namespace Parts
variable {T : PrimitiveDifference} (P : T.Parts)

def weight : ℕ := P.r * P.s^2

theorem near : P.weight*P.x^3 ≤ T.C.natAbs + T.B.natAbs ∧
    T.C.natAbs ≤ P.weight*P.x^3 + T.B.natAbs := by
  have hr := T.rel
  rw [weight, ← P.left]
  exact ⟨(show T.A = T.C + T.B by omega) ▸ Int.natAbs_add_le T.C T.B,
    hr ▸ Int.natAbs_sub_le T.A T.B⟩

/-- A bound on the square factor of B, expressed without |C| or its orders. -/
def smallSquare : Prop :=
  3*P.y^2 ≤ P.r^3 * P.s^2 * P.t * absRad T.C^4

theorem gap_budget (hsq : P.smallSquare) :
    18*T.B.natAbs^3 ≤ P.weight*P.budget^2 := by
  rw [P.right]
  calc
    18*(P.t*P.y^2)^3 ≤ P.t^3*(3*P.y^2)^3 := by
      nlinarith [Nat.zero_le (P.t^3 * P.y^6)]
    _ ≤ P.t^3*(P.r^3 * P.s^2 * P.t * absRad T.C^4)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsq _)
    _ = P.weight*P.budget^2 := by unfold weight budget; ring

/-- A second cube in the interval proves the sixfold bound, including ties. -/
theorem excess_of_second_cube (hsq : P.smallSquare) {z : ℕ} (hne : P.x ≠ z)
    (h₁ : P.weight*z^3 ≤ T.C.natAbs + T.B.natAbs)
    (h₂ : T.C.natAbs ≤ P.weight*z^3 + T.B.natAbs)
    {L : ℝ} (hL : 6 ≤ L) : T.excess L ≤ 0 := by
  obtain ⟨hr,hs,_,hx,_⟩ := P.positive
  have hg := weighted_cube_gap hx hne P.near.1 P.near.2 h₁ h₂
  have hw : 0 < P.weight := Nat.mul_pos hr (pow_pos hs _)
  have hc := Nat.le_of_mul_le_mul_left (hg.trans (P.gap_budget hsq)) hw
  exact (T.excess_antitone hL).trans (P.six_iff.mpr
    ((pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp hc))

theorem unique_cube_of_positive (hsq : P.smallSquare) {L : ℝ} (hL : 6 ≤ L)
    (h : 0 < T.excess L) :
    ∃! z : ℕ, P.weight*z^3 ≤ T.C.natAbs + T.B.natAbs ∧
      T.C.natAbs ≤ P.weight*z^3 + T.B.natAbs := by
  refine ⟨P.x, P.near, ?_⟩
  rintro z ⟨h₁,h₂⟩
  by_contra he
  exact h.not_ge (P.excess_of_second_cube hsq (Ne.symm he) h₁ h₂ hL)

theorem curve_of_second_cube (hsq : P.smallSquare) {z : ℕ} (hne : P.x ≠ z)
    (h₁ : P.weight*z^3 ≤ T.C.natAbs + T.B.natAbs)
    (h₂ : T.C.natAbs ≤ P.weight*z^3 + T.B.natAbs)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (he : E.j / 1728 = T.z)
    {L : ℝ} (hL : 6 ≤ L) :
    totalExcess L E ≤ ∑ᶠ p, exceptionalCost L p :=
  (T.curve_le L hL E he).trans (add_le_of_nonpos_left (P.excess_of_second_cube hsq hne h₁ h₂ hL))

end Parts
end FormalDerivative.Szpiro.PrimitiveDifference
