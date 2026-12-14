import FormalDerivativeCollatz.ReboundSection
import FormalDerivativeCollatz.ScaleFrequency

/-! The upward first returns occur on actual first-arrival paths with
exact frequency in every translated parameter interval. -/

namespace FormalDerivativeCollatz

open Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

theorem scale_rebound_digit_unique (b N : ℕ) :
    ∃! i : ℕ, i ∈ Ico b (b+8^N) ∧ 2*8^N ∣ scalePeak i+7 := by
  let c := 7*(2*8^N)-7
  have hp : 0 < (8:ℕ)^N := by positivity
  have hc : Odd c := by rw [Nat.odd_iff]; unfold c; omega
  have he : c+7 ≡ 0 [MOD 2*8^N] := by
    rw [Nat.modEq_zero_iff_dvd,show c+7 = 7*(2*8^N) by unfold c; omega]
    exact dvd_mul_left _ _
  have hh (i : ℕ) : 2*8^N ∣ scalePeak i+7 ↔
      scaleNext i ≡ shortcut c [MOD 2^(3*N)] := by
    rw [← scale_peak_class hc,pow_succ',pow_mul,show (2:ℕ)^3 = 8 by decide,
      ← Nat.modEq_zero_iff_dvd]
    exact ⟨fun h => Nat.ModEq.add_right_cancel' 7 (h.trans he.symm),
      fun h => (h.add_right 7).trans he⟩
  have hs : shortcut c % 2^(3*N) ∈ range (2^(3*N)) :=
    mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← scale_block_image b (3*N)] at hs
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hs
  rw [show (8:ℕ)^N = 2^(3*N) by rw [pow_mul]; rfl] at *
  refine ⟨i,⟨hi,(hh i).mpr hi'⟩,?_⟩
  rintro j ⟨hj,hj'⟩
  exact scale_block_inj b (3*N) hj hi (((hh j).mp hj').trans (Nat.ModEq.symm hi'))

theorem scale_rebound_returns (N : ℕ) {b : ℕ} (hb : 0 < b) :
    ∃! i : ℕ, i ∈ Ico b (b+8^N) ∧
      ∃ x a : ℕ → ℕ, (∀ j, 2^a j*x (j+1) = 3*x j+1) ∧ (∀ j, Odd (x j)) ∧
        (∀ j < 20*i, x j < 2*3^(20*i)) ∧ 2*3^(20*i) ≤ x (20*i) ∧
        x (20*i) = scalePeak i ∧
        ∀ j < N, let t := 20*i+2*j
                 HistoryPeak (x t) ∧ x (t+1) < x t ∧ ¬ HistoryPeak (x (t+1)) ∧
                 HistoryPeak (x (t+2)) ∧ x t < x (t+2) := by
  obtain ⟨i,⟨hi,hd⟩,hu⟩ := scale_rebound_digit_unique b N
  have hip := hb.trans_le (mem_Ico.mp hi).1
  obtain ⟨he,ho⟩ := scale_peak_spec i
  obtain ⟨x,a,h,hx,_,hy,hl⟩ := arrival_family_path
    (show 0 < 4*i by omega) (by rw [← mul_assoc]; exact he) ho
  rw [← mul_assoc 5 4 i,show (5:ℕ)*4 = 20 by decide] at hy hl
  have hq := Nat.pow_le_pow_right (by decide : 0 < 3) (show 6 ≤ 20*i by omega)
  norm_num at hq
  have hh : 2*3^(20*i) ≤ x (20*i) := by omega
  have ht : x (20*i) < 3^(20*i+1) := by rw [pow_succ]; omega
  have hr := (rebound_run_iff h hx (20*i) N).mpr (by rw [hy]; exact hd)
  refine ⟨i,⟨hi,x,a,h,hx,hl,hh,hy,hr.first_returns h hx ht
    (fun j hj => (hl j hj).le.trans hh) (by omega)⟩,?_⟩
  rintro k ⟨hk,z,d,hz,hzo,_,_,hkt,hs⟩
  apply hu k
  refine ⟨hk,?_⟩
  rw [← hkt,← rebound_run_iff hz hzo]
  intro j hj
  exact ⟨(hs j hj).2.1,(hs j hj).2.2.2.2.le⟩

end FormalDerivativeCollatz
