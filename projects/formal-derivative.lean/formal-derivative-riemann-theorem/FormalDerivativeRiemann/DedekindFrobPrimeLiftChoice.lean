import FormalDerivativeRiemann.DedekindFrobSmoothPowerBands
import FormalDerivativeElementary.ClosedCellRounding

/-! One integer lift per trimmed cell works simultaneously on the full log-dilation set. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

/-- For logarithmic dilation x and lift k, count those primes for which
log p - T + x lies in the trimmed cell [l i, r i] + k log q. -/
noncomputable def liftPrimeScore {ι : Type*} (P : Finset ℕ) (ω : ℕ → ℝ) (T : ℝ)
    (q : ℕ) (l r : ι → ℝ) (i : ι) (x : ℝ) (k : ℤ) : ℝ :=
  ∑ p ∈ P, if Real.log p - T + x ∈ Set.Icc (l i + k*Real.log q) (r i + k*Real.log q)
    then ω p else 0

theorem liftPrimeScore_eq {ι : Type*} (P : Finset ℕ) (ω : ℕ → ℝ) (T : ℝ)
    (q : ℕ) (l r : ι → ℝ) :
    liftPrimeScore P ω T q l r = closedCellScore P ω
      (fun i (k : ℤ) p => l i + k*Real.log q - (Real.log p - T))
      (fun i (k : ℤ) p => r i + k*Real.log q - (Real.log p - T)) := by
  funext i x k
  unfold liftPrimeScore closedCellScore
  refine sum_congr rfl fun p _ => ?_
  have h : Real.log p - T + x ∈ Set.Icc (l i + k*Real.log q) (r i + k*Real.log q) ↔
      x ∈ Set.Icc (l i + k*Real.log q - (Real.log p - T))
        (r i + k*Real.log q - (Real.log p - T)) := by
    simp only [Set.mem_Icc,sub_le_iff_le_add,le_sub_iff_add_le,add_comm x]
  simp only [h]

theorem choose_prime_lifts {ι : Type*} (I : Finset ι) (A : Finset ℤ) (P : Finset ℕ)
    (H : Set ℝ) (ω : ℕ → ℝ) (T : ℝ) (q : ℕ) (l r y : ι → ℝ) (W : ℝ → ℝ)
    {t D b δ : ℝ} (hA : A.Nonempty) (ht : 0 < t)
    (hw : ∀ x, 0 ≤ W x) (hm : ∀ x : ℝ, ∑ k ∈ A, W (x + k*Real.log q) ≤ 1)
    (hx : ∀ i ∈ I, ∀ x ∈ H, ∀ k ∈ A, liftPrimeScore P ω T q l r i x k ∈ Set.Icc (0:ℝ) D)
    (hgap : ∀ x ∈ H, b + δ ≤ (1-t*D) *
      ∑ i ∈ I, ∑ k ∈ A, W (y i + k*Real.log q) * liftPrimeScore P ω T q l r i x k)
    (hsize : ((4 * (I.card * (A.card * P.card)) + 1 : ℕ) : ℝ) < Real.exp (t*δ)) :
    ∃ f : ι → ℤ, (∀ i, f i ∈ A) ∧ ∀ x ∈ H, b < ∑ i ∈ I, liftPrimeScore P ω T q l r i x (f i) := by
  rw [liftPrimeScore_eq] at hx hgap ⊢
  exact round_closed_cells A I P H (fun i k => W (y i + k*Real.log q)) ω _ _ hA ht
    (fun _ _ _ _ => hw _) (fun i _ => hm (y i)) hx hgap hsize

end FormalDerivativeRiemann.Dedekind
