import FormalDerivativeRiemann.DedekindEdgeDisk

/-! The moving envelope is selected using only positive ideal counts and prime interval errors, independently of the signed inverse sums. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

noncomputable def primeTolerance (j : ℕ) : ℝ :=
  (1 / ((j:ℝ)+1)) / (1 + ∑ i ∈ Icc 1 j, ‖normCount K i‖)

theorem primeTolerance_pos (j : ℕ) : 0 < primeTolerance K j := by
  unfold primeTolerance
  positivity

def primeAccuracy (N j : ℕ) : Prop :=
  ∀ n ≥ N, ∀ d ∈ Icc 1 j, ∀ m ∈ Icc 1 d,
    |Real.log n * cofactorMass K n d m / n - (1/(m:ℝ) - 1/(d:ℝ))| < primeTolerance K j

theorem primeAccuracy_eventually (j : ℕ) : ∀ᶠ N : ℕ in atTop, primeAccuracy K N j := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ d ∈ Icc 1 j, ∀ m ∈ Icc 1 d,
      |Real.log n * cofactorMass K n d m / n - (1/(m:ℝ) - 1/(d:ℝ))| < primeTolerance K j := by
    refine (eventually_all_finset _).mpr fun d _ => ?_
    refine (eventually_all_finset _).mpr fun m hm => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp
      (cofactorMass_mean K (mem_Icc.mp hm).1 (mem_Icc.mp hm).2) _ (primeTolerance_pos K j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨N,fun n hn i hi => hN i (hn.trans hi)⟩

noncomputable def primeEnvelope (N : ℕ) := Nat.findGreatest (primeAccuracy K N) N.sqrt

theorem primeEnvelope_le (N : ℕ) : primeEnvelope K N ≤ N.sqrt :=
  Nat.findGreatest_le _

theorem primeEnvelope_spec (N : ℕ) : primeAccuracy K N (primeEnvelope K N) := by
  have h : primeAccuracy K N 0 := by simp [primeAccuracy]
  exact Nat.findGreatest_spec (Nat.zero_le N.sqrt) h

theorem primeEnvelope_mono : Monotone (primeEnvelope K) := by
  intro n m h
  have he : primeAccuracy K m (primeEnvelope K n) :=
    fun i hi => primeEnvelope_spec K n i (h.trans hi)
  exact Nat.le_findGreatest ((primeEnvelope_le K n).trans (Nat.sqrt_le_sqrt h)) he

theorem primeEnvelope_unbounded : Tendsto (primeEnvelope K) atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [primeAccuracy_eventually K j,eventually_ge_atTop (j*j)] with n hn hj
  exact Nat.le_findGreatest (Nat.le_sqrt.mpr hj) hn

end FormalDerivativeRiemann.Dedekind
