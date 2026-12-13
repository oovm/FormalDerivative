import FormalDerivativeRiemann.DedekindFrobDisjointCores
import FormalDerivativeElementary.DilationPacking

/-! Fixed witnesses in ordered intervals force a total logarithmic width bounded independently of the scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem stretch_fixed_prime_packing {m n : ℕ} {T : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : 1 ≤ T) (x y : Fin m → ℕ) (hx : ∀ i, n ≤ 6*x i) (hy : ∀ i, y i ≤ 2*n)
    (hgap : ∀ i j, i < j → y i ≤ x j)
    (hp : ∀ i, ∃ p, ∀ t : ℝ, 1 ≤ t → t ≤ T → p ∈ stretchedPrimes t (x i) (y i)) :
    T^m < 12 := by
  refine dilation_packing hm (Nat.cast_pos.mpr hn) ht (fun i => x i) (fun i => y i)
    (fun i => by exact_mod_cast hx i) (fun i => by exact_mod_cast hy i)
    (fun i j hij => Nat.cast_le.mpr (hgap i j hij)) ?_
  intro i
  obtain ⟨p,hp'⟩ := hp i
  have hu := (mem_stretchedPrimes (zero_le_one.trans ht)).mp (hp' T ht le_rfl)
  have hl := (mem_stretchedPrimes zero_le_one).mp (hp' 1 le_rfl ht)
  exact hu.2.1.trans_le (by simpa only [one_mul] using hl.2.2)

theorem stretch_log_budget {m n : ℕ} {T : ℝ} (hm : 0 < m) (hn : 0 < n)
    (ht : 1 ≤ T) (x y : Fin m → ℕ) (hx : ∀ i, n ≤ 6*x i) (hy : ∀ i, y i ≤ 2*n)
    (hgap : ∀ i j, i < j → y i ≤ x j)
    (hp : ∀ i, ∃ p, ∀ t : ℝ, 1 ≤ t → t ≤ T → p ∈ stretchedPrimes t (x i) (y i)) :
    (m:ℝ) * Real.log T < Real.log 12 := by
  rw [← Real.log_pow]
  exact Real.log_lt_log (pow_pos (zero_lt_one.trans_le ht) _)
    (stretch_fixed_prime_packing hm hn ht x y hx hy hgap hp)

end FormalDerivativeRiemann.Dedekind
