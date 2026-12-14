import FormalDerivativeCollatz.MatchInvariants

/-!
# Recover and eliminate a shared endpoint across two arbitrary intervals

All inputs are normalized by the same power of three at a given time.
The two errors from the first interval have already been scaled by
the respective powers of two divided by the larger one.
-/
namespace FormalDerivativeCollatz
set_option autoImplicit false

/-- The endpoint is recovered only after multiplication by the pivot b-a. -/
theorem recover_gap_endpoint {a b c x₀ y₀ x₁ y₁ E : ℚ}
    (hx : |a*x₁ - c*x₀| ≤ E) (hy : |b*y₁ - c*y₀| ≤ E) :
    |(b-a)*x₁ - (c*(y₀-x₀) - b*(y₁-x₁))| ≤ 2*E := by
  rw [show (b-a)*x₁ - (c*(y₀-x₀) - b*(y₁-x₁)) =
    (b*y₁-c*y₀) - (a*x₁-c*x₀) by ring]
  exact (abs_sub _ _).trans ((add_le_add hy hx).trans (by ring_nf; exact le_rfl))

/-- For a later interval use a single difference of slopes on the first error. -/
theorem propagate_gap_error {x₁ y₁ x₂ y₂ p q θ R E D β : ℚ}
    (hθ : |θ| ≤ 1) (hβ : |q-p| ≤ β)
    (hr : |θ*x₁-R| ≤ 2*E)
    (hx : |x₂-p*x₁| ≤ D) (hy : |y₂-q*y₁| ≤ D) :
    |θ*((y₂-x₂)-q*(y₁-x₁))-(q-p)*R| ≤ 2*D + β*(2*E) := by
  have hd : |(y₂-q*y₁)-(x₂-p*x₁)| ≤ 2*D := by
    apply (abs_sub _ _).trans
    linarith
  rw [show θ*((y₂-x₂)-q*(y₁-x₁))-(q-p)*R =
    θ*((y₂-q*y₁)-(x₂-p*x₁)) + (q-p)*(θ*x₁-R) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul hθ hd (abs_nonneg _) zero_le_one
  rw [one_mul] at h₁
  exact add_le_add h₁ (mul_le_mul hβ hr (abs_nonneg _) ((abs_nonneg _).trans hβ))

/-- With the normalized time bounds, the two lengths are charged once each.
Here T = 3^t, A = (3/2)^g and B = (3/2)^w. -/
theorem two_gap_elimination {a b c x₀ y₀ x₁ y₁ x₂ y₂ p q E D β T A B : ℚ}
    (hx : |a*x₁-c*x₀| ≤ E) (hy : |b*y₁-c*y₀| ≤ E)
    (hx' : |x₂-p*x₁| ≤ D) (hy' : |y₂-q*y₁| ≤ D)
    (hab : |b-a| ≤ 1) (hpq : |q-p| ≤ β) (ht : 0 ≤ T)
    (hd : T*D ≤ B) (he : T*β*E ≤ B*A) (ha : 1 ≤ A) (hb : 0 ≤ B) :
    T * |(b-a)*((y₂-x₂)-q*(y₁-x₁))-(q-p)*(c*(y₀-x₀)-b*(y₁-x₁))| ≤
      4*(B*A) := by
  have h := propagate_gap_error hab hpq (recover_gap_endpoint hx hy) hx' hy'
  apply (mul_le_mul_of_nonneg_left h ht).trans
  linarith only [hd, he, mul_le_mul_of_nonneg_left ha hb]

end FormalDerivativeCollatz
