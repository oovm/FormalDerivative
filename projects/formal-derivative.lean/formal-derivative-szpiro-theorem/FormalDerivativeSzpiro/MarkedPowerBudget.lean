import FormalDerivativeSzpiro.MarkedPowerLocal
import FormalDerivativeElementary.GeometricSumHeight

/-! The old support is paid once. Repeated zeros of the geometric sum
increase the height deficit, even if they lie over primes dividing n. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def powerNewSupport (x : K) (n : ℕ) : ℝ :=
  ∑ᶠ P : Place K, powerNewFee P x n

theorem powerNewFee_terms {x : K} {n : ℕ} (h1 : x^n ≠ 1) :
    Function.HasFiniteSupport (fun P : Place K => powerNewFee P x n) := by
  refine Set.Finite.subset (firstLayer_terms (inv_ne_zero (powerSum_ne_zero h1))) ?_
  intro P hP
  change powerNewFee P x n ≠ 0 at hP
  unfold powerNewFee at hP
  split at hP
  · exact hP
  · exact (hP rfl).elim

theorem joint_power_eq {x : K} {n : ℕ} (hx : x ≠ 0) (hn : 0 < n) (h1 : x^n ≠ 1) :
    joint (x^n) = joint x + powerNewSupport x n := by
  have hx1 : x ≠ 1 := fun e => h1 (by rw [e,one_pow])
  change (∑ᶠ P : Place K, markedFee P (x^n)) =
    (∑ᶠ P : Place K, markedFee P x) + ∑ᶠ P : Place K, powerNewFee P x n
  rw [← finsum_add_distrib (markedFee_terms hx hx1) (powerNewFee_terms h1)]
  exact finsum_congr fun P => markedFee_power P hn h1

theorem powerNewSupport_le {x : K} {n : ℕ} (h1 : x^n ≠ 1) :
    powerNewSupport x n ≤ chartRad (powerSum x n)⁻¹ := by
  apply finsum_le_finsum (powerNewFee_terms h1)
    (firstLayer_terms (inv_ne_zero (powerSum_ne_zero h1)))
  intro P
  change powerNewFee P x n ≤ firstLayer P (powerSum x n)⁻¹
  unfold powerNewFee
  split
  · exact le_rfl
  · unfold firstLayer
    split
    · exact weight_nonneg P
    · exact le_rfl

theorem joint_power_budget {x : K} {n : ℕ} (hx : x ≠ 0) (hn : 0 < n) (h1 : x^n ≠ 1) :
    joint (x^n) + repeatMass (powerSum x n)⁻¹ ≤
      joint x + ((n:ℝ)-1)*logHeight₁ x + totalWeight K * Real.log n := by
  have hh : logHeight₁ (powerSum x n) ≤
      totalWeight K * Real.log n + ((n:ℝ)-1)*logHeight₁ x :=
    FormalDerivativeElementary.geom_logHeight x hn
  rw [joint_power_eq hx hn h1, repeat_eq (inv_ne_zero (powerSum_ne_zero h1)), logHeight₁_inv]
  linarith only [hh,powerNewSupport_le h1]

theorem power_deficit_transfer {x : K} {n : ℕ} (hx : x ≠ 0) (hn : 0 < n) (h1 : x^n ≠ 1)
    (δ : ℝ) :
    (1-δ)*logHeight₁ x - joint x + repeatMass (powerSum x n)⁻¹ ≤
      (1-δ/(n:ℝ))*logHeight₁ (x^n) - joint (x^n) + totalWeight K * Real.log n := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [logHeight₁_pow,← mul_assoc,sub_mul 1 (δ/(n:ℝ)) (n:ℝ),one_mul,div_mul_cancel₀ _ hn']
  linarith only [joint_power_budget hx hn h1]

end FormalDerivative.Szpiro.FieldProfile.Line
