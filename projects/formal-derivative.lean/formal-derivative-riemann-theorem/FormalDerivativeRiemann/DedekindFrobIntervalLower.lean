import FormalDerivativeRiemann.DedekindFrobPermutationWeight
import FormalDerivativeRiemann.DedekindPrimeIdealMean
import FormalDerivativeElementary.LogIntervalLower

/-! Fixed positive intervals. The permutation readout has an unconditional
mean; isolating a single prescribed automorphism needs its own mean. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset NumberField Filter Topology FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

/-- Use the half-open convention a < s p ≤ b, including exact integral endpoints. -/
noncomputable def scaledInterval (a b s : ℝ) : Finset ℕ :=
  Ioc ⌊a * s⁻¹⌋₊ ⌊b * s⁻¹⌋₊

theorem mem_scaledInterval {a b s : ℝ} (ha : 0 < a) (hab : a < b) (hs : 0 < s) (k : ℕ) :
    k ∈ scaledInterval a b s ↔ a < s * k ∧ s * k ≤ b := by
  have hb := ha.trans hab
  rw [scaledInterval, mem_Ioc, Nat.floor_lt (by positivity : 0 ≤ a * s⁻¹),
    Nat.le_floor_iff (by positivity : 0 ≤ b * s⁻¹), ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_lt_iff₀ hs, le_div_iff₀ hs, mul_comm (k : ℝ)]

theorem interval_weight_of_theta {A w : ℕ → ℝ} {d a b c : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hab : a < b)
    (hA : ∀ p : ℕ, p.Prime → 0 ≤ A p)
    (hm : Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n, A p) / (n:ℝ)) atTop (𝓝 d))
    (hw : ∀ᶠ k : ℕ in atTop, w k = if k.Prime then A k * ((k:ℝ)-1)/(k:ℝ)^2 else 0)
    (hc : c < d * (Real.log b - Real.log a)) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ k ∈ scaledInterval a b s, w k := by
  let F := fun n : ℕ => ∑ p ∈ Nat.primesLE n, A p
  have step (k : ℕ) : F (k+1) - F k = if (k+1).Prime then A (k+1) else 0 := by
    unfold F
    rw [Nat.primesLE_succ]
    split
    · rw [sum_insert (by simp [Nat.mem_primesLE]), add_sub_cancel_right]
    · rw [sub_self]
  have hi : ∀ᶠ k : ℕ in atTop, 0 ≤ F (k+1) - F k := by
    exact Eventually.of_forall fun k => by
      rw [step]
      split
      · exact hA _ (by assumption)
      · exact le_rfl
  have he : ∀ᶠ k : ℕ in atTop, (F (k+1) - F k) * ((k:ℝ)+1-1)/((k:ℝ)+1)^2 ≤ w (k+1) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hw
    filter_upwards [eventually_ge_atTop N] with k hk
    rw [step, hN (k+1) (Nat.le_succ_of_le hk)]
    split <;> simp
  exact tendsto_inv_nhdsGT_zero.eventually (log_interval_eventually hd ha hab hm hi he hc)

theorem linear_interval_lower (K : Type*) [Field K] [NumberField K] {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : c < Real.log b - Real.log a) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s, linearLogWeight K p :=
  interval_weight_of_theta (A := splitWeight K) zero_lt_one ha hab
    (fun _ hp => splitWeight_nonneg K hp) (splitTheta_mean K)
    (Eventually.of_forall fun _ => rfl) (by simpa using hc)

theorem permutation_interval_lower (θ : 𝓞 K) (he : 0 < θ.exponent) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : c < Real.log b - Real.log a) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s,
      permutationWeight (minpoly ℚ (θ : K)) p := by
  apply interval_weight_of_theta (A := splitWeight K) zero_lt_one ha hab
    (fun _ hp => splitWeight_nonneg K hp) (splitTheta_mean K) _ (by simpa using hc)
  filter_upwards [eventually_gt_atTop (frobThreshold θ)] with p hp
  exact permutationWeight_eq θ he hp

theorem place_interval_lower_of_mean (g : K ≃ₐ[ℚ] K) {a b c : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hm : Tendsto (fun n : ℕ => (∑ p ∈ Nat.primesLE n,
      placePrimeMass K g p * Real.log p) / (n:ℝ)) atTop (𝓝 (1 / (Module.finrank ℚ K : ℝ))))
    (hc : c < (Real.log b - Real.log a) / Module.finrank ℚ K) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, c < ∑ p ∈ scaledInterval a b s, placeLogWeight g p := by
  have hd : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  apply interval_weight_of_theta (A := fun p => placePrimeMass K g p * Real.log p)
    (one_div_pos.mpr hd) ha hab _ hm _ (by rwa [one_div, inv_mul_eq_div])
  · intro p hp
    let _ : Fact p.Prime := ⟨hp⟩
    unfold placePrimeMass
    rw [dite_eq_left hp]
    exact mul_nonneg (rationalPlaceMass_mem p g).1 (Real.log_nonneg (by exact_mod_cast hp.one_le))
  · exact Eventually.of_forall fun p => by
      by_cases hp : p.Prime
      · simp [placeLogWeight, hp]
      · simp [placeLogWeight, placePrimeMass, hp]

end FormalDerivativeRiemann.Dedekind
