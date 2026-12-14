import FormalDerivativeCollatz.FirstHitResidue
import FormalDerivativeCollatz.OrdinaryOrbit

/-! Count the parity of the input to each ordinary step, excluding the endpoint. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def ordinaryOdds (d n : ℕ) : ℕ := ∑ j ∈ range d, ordinary^[j] n % 2

private theorem ordinaryOdds_succ (d n : ℕ) :
    ordinaryOdds (d+1) n = ordinaryOdds d n + ordinary^[d] n % 2 := by
  rw [ordinaryOdds,ordinaryOdds,sum_range_succ]

theorem shortcut_ordinary_counts (n k : ℕ) :
    ordinary^[k + oddSteps k n] n = shortcut^[k] n ∧
    ordinaryOdds (k + oddSteps k n) n = oddSteps k n := by
  induction k with
  | zero => simp [ordinaryOdds,oddSteps]
  | succ k ih =>
    obtain ⟨hx,hc⟩ := ih
    rw [oddSteps_succ]
    rcases Nat.mod_two_eq_zero_or_one (shortcut^[k] n) with he|he
    · rw [he,add_zero,show k+1+oddSteps k n = k+oddSteps k n+1 by omega,
        ordinaryOdds_succ,hc,iterate_succ_apply',hx,he,iterate_succ_apply']
      simp [ordinary,shortcut,he]
    · have hstep : ordinary (shortcut^[k] n) = 3 * shortcut^[k] n + 1 := by
        simp [ordinary,he]
      have hmod : (3 * shortcut^[k] n + 1) % 2 = 0 := by omega
      rw [he,show k+1+(oddSteps k n+1) = k+oddSteps k n+1+1 by omega,
        ordinaryOdds_succ,ordinaryOdds_succ,hc,iterate_succ_apply',iterate_succ_apply',
        hx,hstep,hmod,he,iterate_succ_apply']
      simp [ordinary,shortcut,he,hmod]

private theorem ordinary_one_tick {d n : ℕ} (he : ordinary^[d] n = 1) :
    ∃ k, d = k + oddSteps k n := by
  have aux : ∀ b : ℕ, d ≤ b + oddSteps b n → ∃ k, d = k + oddSteps k n := by
    intro b
    induction b with
    | zero => exact fun h => ⟨0,by simpa [oddSteps] using h⟩
    | succ b ih =>
      intro hb
      by_cases h : d ≤ b + oddSteps b n
      · exact ih h
      by_cases h' : d = b+1 + oddSteps (b+1) n
      · exact ⟨b+1,h'⟩
      rw [oddSteps_succ] at hb h'
      have hodd : shortcut^[b] n % 2 = 1 := by omega
      have hd : d = b + oddSteps b n + 1 := by omega
      rw [hd,iterate_succ_apply',(shortcut_ordinary_counts n b).1,
        show ordinary (shortcut^[b] n) = 3 * shortcut^[b] n + 1 by simp [ordinary,hodd]] at he
      omega
  exact aux d (by omega)

theorem ordinary_first_hit_counts {n d : ℕ} (he : ordinary^[d] n = 1)
    (hf : ∀ j < d, ordinary^[j] n ≠ 1) :
    ∃ k, d = k + oddSteps k n ∧ ordinaryOdds d n = oddSteps k n ∧
      shortcut^[k] n = 1 ∧ ∀ j < k, shortcut^[j] n ≠ 1 := by
  obtain ⟨k,hk⟩ := ordinary_one_tick he
  subst d
  obtain ⟨hx,hc⟩ := shortcut_ordinary_counts n k
  refine ⟨k,rfl,hc,hx.symm.trans he,?_⟩
  intro j hj h
  have hm : Monotone (fun t => oddSteps t n) :=
    monotone_nat_of_le_succ (fun t => by rw [oddSteps_succ]; omega)
  exact hf _ (Nat.add_lt_add_of_lt_of_le hj (hm hj.le)) ((shortcut_ordinary_counts n j).1.trans h)

theorem ordinary_first_hit_residue {n d : ℕ} (hn : 0 < n) (he : ordinary^[d] n = 1)
    (hf : ∀ j < d, ordinary^[j] n ≠ 1) :
    (2 : ℝ) ^ (d - ordinaryOdds d n) / ((n : ℝ) * 3 ^ ordinaryOdds d n) ∈
      Set.Icc (1 : ℝ) (Real.exp (3136 / 3)) := by
  obtain ⟨k,hd,ho,hk,hf'⟩ := ordinary_first_hit_counts he hf
  rw [ho,show d - oddSteps k n = k by omega]
  exact first_hit_residue_bound hn hk hf'

end FormalDerivativeCollatz
