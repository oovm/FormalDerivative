import FormalDerivativeCollatz.QuarterRun
import FormalDerivativeCollatz.ScaleFrequency

/-! In each parameter block a prescribed descending word occurs on
the actual first-arrival path. Every new odd value misses the section. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem two_block {a : ℕ → ℕ} {i k : ℕ}
    (hw : branchBlock a i k = List.replicate k 2) : ∀ j < k, a (i+j) = 2 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [branchBlock,List.replicate_succ,List.cons.injEq] at hw
    rintro (_|j) hj
    · exact hw.1
    rw [show i+j.succ = i+1+j by omega]
    exact ih hw.2 j (by omega)

theorem scale_return_gap (N : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃! i : ℕ, i ∈ Ico b (b+4^N) ∧ Realizes (List.replicate N 2) (scalePeak i) ∧
      ∃ x a : ℕ → ℕ, (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
        (∀ j < 20*i, x j < 2*3^(20*i)) ∧ 2*3^(20*i) ≤ x (20*i) ∧
        x (20*i) = scalePeak i ∧ HistoryPeak (x (20*i)) ∧
        ∀ j < N, a (20*i+j) = 2 ∧ x (20*i+j+1) < x (20*i+j) ∧
          486 ≤ x (20*i+j+1) ∧ ¬ HistoryPeak (x (20*i+j+1)) := by
  have hs : (List.replicate N (2:ℕ)).sum = 2*N := by simp [List.sum_replicate,Nat.mul_comm]
  have hu := scale_word_unique (w := List.replicate N 2)
    (by intro c hc; simp at hc; omega) b
  rw [hs,pow_mul,show (2:ℕ)^2 = 4 by decide] at hu
  obtain ⟨i,⟨hi,hr⟩,hu⟩ := hu
  have hip := hb.trans_le (mem_Ico.mp hi).1
  obtain ⟨he,ho⟩ := scale_peak_spec i
  obtain ⟨ha,hp⟩ := scale_peak_arrival hip
  obtain ⟨x,a,h,hx,_,hy,hl⟩ := arrival_family_path
    (show 0 < 4*i by omega) (by rw [← mul_assoc]; exact he) ho
  have hh := ha.1
  rw [← mul_assoc 5 4 i,show (5:ℕ)*4 = 20 by decide] at hy hl hh
  refine ⟨i,⟨hi,hr,x,a,h,hx,hl,by rw [hy]; exact hh,hy,by rw [hy]; exact hp,?_⟩,
    fun z hz => hu z ⟨hz.1,hz.2.1⟩⟩
  have hw := realizes_word_unique_of_odd _ _ _ (hx (20*i))
    (realizes_branchBlock x a h hx (20*i) N) (by rw [hy]; exact hr :
      Realizes (List.replicate N 2) (x (20*i))) (by rw [branchBlock_length,List.length_replicate])
  let v := fun j => x (20*i+j)
  have hv : 1000000 ≤ v 0 := by
    change 1000000 ≤ x (20*i)
    rw [hy]
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 13 ≤ 20*i by omega)
    norm_num at this
    omega
  have ht (j : ℕ) (hj : j < N) : 4*v (j+1) = 3*v j+1 := by
    have hh' := h (20*i+j)
    rw [two_block hw j hj,show (2:ℕ)^2 = 4 by decide,add_assoc] at hh'
    exact hh'
  intro j hj
  refine ⟨two_block hw j hj,?_⟩
  rw [add_assoc (20*i) j 1]
  exact quarter_run_avoids_history hv ht j hj

end FormalDerivativeCollatz
