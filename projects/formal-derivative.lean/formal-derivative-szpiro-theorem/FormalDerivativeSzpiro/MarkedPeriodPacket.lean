import FormalDerivativeSzpiro.MarkedPeriodDistance

/-! A finite list of residue classes and Fermat depths separates inputs
once its logarithmic mass exceeds the sum of their two heights. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem period_packet_bound (S : Finset (Place K)) (t : Place K → ℤ)
    {x y : K} (hne : x ≠ y) (hx : 0 < logHeight₁ x) (hy : 0 < logHeight₁ y)
    (hc : ∀ P ∈ S, P.valuation K y = 1 ∧ P.valuation K (x-y) < 1 ∧
      t P ≤ fermatDepth P x ∧ t P ≤ fermatDepth P y) :
    (∑ P ∈ S, (t P : ℝ)*weight P) ≤
      logHeight₁ x + logHeight₁ y + totalWeight K * Real.log 2 := by
  let z := (x-y)⁻¹
  have hz : z ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hne)
  let f (P : Place K) := Real.posLog (FinitePlace.mk P z)
  have hf : Function.HasFiniteSupport f := positive_terms hz
  let U := S ∪ hf.toFinset
  have hs : Function.support f ⊆ ↑U := fun P hP =>
    mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr hP)
  have hsum : (∑ P ∈ U, f P) ≤ logHeight₁ z := by
    rw [← finsum_eq_sum_of_support_subset _ hs,← sum_positive z,placeSum]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)
  have hb : (∑ P ∈ S, (t P : ℝ)*weight P) ≤ ∑ P ∈ S, f P := by
    apply sum_le_sum
    intro P hP
    obtain ⟨hu,hr,ha,hb⟩ := hc P hP
    have ht := (le_min ha hb).trans (shared_period_depth P hne hx hy hu hr)
    unfold f
    rw [Real.posLog,finite_log_eq P hz,show z = (x-y)⁻¹ from rfl,
      trace_inverse_order P (sub_ne_zero.mpr hne),Int.cast_neg,neg_neg]
    exact (mul_le_mul_of_nonneg_right (Int.cast_le.mpr ht) (weight_nonneg P)).trans
      (le_max_right _ _)
  have hu : (∑ P ∈ S, f P) ≤ ∑ P ∈ U, f P :=
    sum_le_sum_of_subset_of_nonneg (show S ⊆ U from fun _ h => mem_union_left _ h)
      (fun _ _ _ => Real.posLog_nonneg)
  have hh := (hb.trans hu).trans hsum
  unfold z at hh
  rw [logHeight₁_inv] at hh
  exact hh.trans (by linarith only [logHeight₁_sub_le x y])

theorem period_packet_unique (S : Finset (Place K)) (t : Place K → ℤ)
    {H : ℝ} (ht : 2*H + totalWeight K * Real.log 2 < ∑ P ∈ S, (t P:ℝ)*weight P)
    {x y : K} (hx : 0 < logHeight₁ x) (hy : 0 < logHeight₁ y)
    (hxH : logHeight₁ x ≤ H) (hyH : logHeight₁ y ≤ H)
    (hc : ∀ P ∈ S, P.valuation K y = 1 ∧ P.valuation K (x-y) < 1 ∧
      t P ≤ fermatDepth P x ∧ t P ≤ fermatDepth P y) : x = y := by
  by_contra hne
  linarith only [ht,hxH,hyH,period_packet_bound S t hne hx hy hc]

theorem shared_geometric_depth_bound (S : Finset (Place K)) {n : ℕ} (hp : n.Prime)
    {x y : K} (hne : x ≠ y) (hx : 0 < logHeight₁ x) (hy : 0 < logHeight₁ y)
    (hc : ∀ P ∈ S, P.valuation K x = 1 ∧ P.valuation K (1-x) = 1 ∧
      P.valuation K y = 1 ∧ P.valuation K (1-y) = 1 ∧ P.valuation K (x-y) < 1 ∧
      0 < ord P (powerSum x n) ∧ 0 < ord P (powerSum y n)) :
    (∑ P ∈ S, ((min (ord P (powerSum x n)) (ord P (powerSum y n)) : ℤ) : ℝ)*weight P) ≤
      logHeight₁ x + logHeight₁ y + totalWeight K * Real.log 2 := by
  apply period_packet_bound S (fun P => min (ord P (powerSum x n)) (ord P (powerSum y n))) hne hx hy
  intro P hP
  obtain ⟨hx₀,hx₁,hy₀,hy₁,hr,hgx,hgy⟩ := hc P hP
  have ha := (new_prime_fermat_depth P hp (positive_height_power_ne_one hx hp.pos) hx₀ hx₁ hgx).2
  have hb := (new_prime_fermat_depth P hp (positive_height_power_ne_one hy hp.pos) hy₀ hy₁ hgy).2
  exact ⟨hy₀,hr,(min_le_left _ _).trans_eq ha,(min_le_right _ _).trans_eq hb⟩

end FormalDerivative.Szpiro.FieldProfile.Line
