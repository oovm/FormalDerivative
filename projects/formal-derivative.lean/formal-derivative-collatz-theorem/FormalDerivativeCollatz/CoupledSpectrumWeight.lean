import FormalDerivativeCollatz.CoupledSpectrumFork

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

noncomputable def normalizedClock (u : ℕ) (c : ℕ × ℕ) (q : ℝ) : ℝ :=
  exp (q * (clockGain c - log (3*u+1 : ℕ)))

/-- Distinct arrival derivatives at the same fork all count. The bound
also holds for the union of the odd points of all positive cycles. -/
theorem spine_spectrum_sum {ι : Type*} {S : Set ℕ} (hs : ForwardSpine S)
    {u : ι → ℕ} (hi : Injective u) (hm : ∀ i, u i ∈ S)
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) (A : Finset (SpectrumIndex u)) :
    ∑ p ∈ A, normalizedClock (u p.val.1) p.val.2 q ≤ 307799 / (1-31/exp (q * log 32)) := by
  choose v hv he ho hl using spectrum_witness hs hm
  have hd : DistinctEntries A v (fun p => p.val.2.1+1) (fun p => shortcut (u p.val.1)) := by
    intro i _ j _ hh
    simp only [Prod.mk.injEq, Nat.succ.injEq, ho] at hh
    exact Subtype.ext (Prod.ext (hi (hs.inj (hm _) (hm _) hh.1))
      (Prod.ext hh.2.1 hh.2.2))
  refine spectrum_sum hs hd (fun i _ => he i) (fun i _ => hv i) hb ?_
  intro i _ r hr
  have hh := Real.log_le_log (by positivity : (0:ℝ) < 32^r)
    (by exact_mod_cast hr : (32:ℝ)^r ≤ v i)
  rw [Real.log_pow] at hh
  rw [normalizedClock, ← Real.exp_nat_mul, ← Real.exp_neg, Real.exp_le_exp]
  have hk := mul_le_mul_of_nonneg_left ((hl i).trans (neg_le_neg hh)) hq
  linarith

theorem spine_spectrum_summable {ι : Type*} {S : Set ℕ} (hs : ForwardSpine S)
    {u : ι → ℕ} (hi : Injective u) (hm : ∀ i, u i ∈ S)
    {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    Summable (fun p : SpectrumIndex u => normalizedClock (u p.val.1) p.val.2 q) :=
  summable_of_sum_le (fun _ => (exp_pos _).le) (spine_spectrum_sum hs hi hm hq hb)

theorem cycle_spectrum_summable {q : ℝ} (hq : 0 ≤ q) (hb : 31 < exp (q * log 32)) :
    Summable (fun p : SpectrumIndex (fun n : {n : ℕ // Returns n} => n.val) =>
      normalizedClock p.val.1.val p.val.2 q) :=
  spine_spectrum_summable cycle_spine Subtype.val_injective (fun i => i.property) hq hb

end FormalDerivativeCollatz.Coupling
