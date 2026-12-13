import FormalDerivativeRiemann.DedekindFrobTrimmedRecurrence
import FormalDerivativeElementary.LiftedLogDomain

/-! Collapse the trimmed scores to a single filtered prime sum without multiplicities. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset FormalDerivativeElementary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

def bufferedLogCells (N : ℕ) (L ε : ℝ) (c : ℕ → ℝ) (f : ℕ → ℤ) : Set ℝ :=
  {x | ∃ i < N, x ∈ Set.Icc (c i + ε + f i * L) (c (i+1) - ε + f i * L)}

theorem bufferedLogCells.stable {N : ℕ} {x L ε : ℝ} {c : ℕ → ℝ} {f : ℕ → ℤ}
    (hx : x ∈ bufferedLogCells N L ε c f) {u : ℝ} (hu : |u| < ε) :
    x + u ∈ liftedLogDomain N L c f := by
  obtain ⟨i,hi,hl,hr⟩ := hx
  obtain ⟨ha,hb⟩ := abs_lt.mp hu
  exact ⟨i,hi,by linarith only [hl,ha],by linarith only [hr,hb]⟩

theorem lifted_prime_sum {P : Finset ℕ} {N q : ℕ} {ε : ℝ} {c : ℕ → ℝ}
    (hc : dispersedMesh P (fun p : ℕ => Real.log p) N (Real.log q) ε c)
    (hq : 1 < q) (he : 0 < ε) (f : ℕ → ℤ) (ω : ℕ → ℝ) (T x : ℝ) :
    (∑ i ∈ range N, liftPrimeScore P ω T q
      (fun j => c j + ε) (fun j => c (j+1) - ε) i x (f i)) =
    ∑ p ∈ P.filter (fun p : ℕ => Real.log p - T + x ∈ bufferedLogCells N (Real.log q) ε c f),
      ω p := by
  have hL := Real.log_pos (show (1:ℝ) < q by exact_mod_cast hq)
  unfold liftPrimeScore
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  let z := Real.log p - T + x
  let hit := fun i : ℕ => z ∈ Set.Icc (c i + ε + f i * Real.log q)
    (c (i+1) - ε + f i * Real.log q)
  have inside (i : ℕ) (hi : hit i) :
      z ∈ Set.Ico (c i + f i * Real.log q) (c (i+1) + f i * Real.log q) :=
    ⟨by linarith only [hi.1,he],by linarith only [hi.2,he]⟩
  split_ifs with hz
  · obtain ⟨i,hi,hx⟩ := hz
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · exact if_pos hx
    · intro j hj hji
      exact if_neg fun hy => hji (hc.cell_unique hL (mem_range.mp hj) hi
        (inside j hy) (inside i hx)).1
  · exact sum_eq_zero fun i hi => if_neg fun hy => hz ⟨i,mem_range.mp hi,hy⟩

end FormalDerivativeRiemann.Dedekind
