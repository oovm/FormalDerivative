import FormalDerivativeCollatz.ArrivalFuture
import FormalDerivativeCollatz.VisitCount

/-! Restrict to p = 4n to keep the endpoint odd. Its first shortcut tick
uses that fixed bit, leaving an odd displacement at every binary scale. -/

namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 900000

def scalePeak (n : ℕ) : ℕ := (23*3^(20*n)+1)/8

def scaleNext (n : ℕ) : ℕ := shortcut (scalePeak n)

theorem scale_peak_spec (n : ℕ) :
    8*scalePeak n = 23*3^(20*n)+1 ∧ Odd (scalePeak n) := by
  have he : (3:ℕ)^(20*n) ≡ 1 [MOD 16] := by
    rw [pow_mul]
    simpa using (show (3:ℕ)^20 ≡ 1 [MOD 16] by decide).pow n
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add
    (show 1 ≤ (3:ℕ)^(20*n) by exact Nat.one_le_pow _ _ (by decide))).mp he.symm
  have hs : scalePeak n = 3+46*k := by
    unfold scalePeak
    rw [hk]
    omega
  rw [hs,hk,Nat.odd_iff]
  omega

theorem scale_peak_arrival {n : ℕ} (hn : 0 < n) :
    ExactArrival (4*n) (scalePeak n) ∧ HistoryPeak (scalePeak n) := by
  obtain ⟨he,ho⟩ := scale_peak_spec n
  exact arrival_family (by omega) (by rw [← mul_assoc]; exact he) ho

theorem scale_peak_lower (n : ℕ) : 2^n ≤ scalePeak n := by
  have hl : 2^n ≤ 3^(20*n) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have he := (scale_peak_spec n).1
  omega

theorem scale_peak_shift (n r : ℕ) :
    ∃ u : ℕ, Odd u ∧ scalePeak (n+2^r) = scalePeak n + 2^(r+1)*u := by
  obtain ⟨d,hd,he⟩ := scale_power_odd (r+1)
  refine ⟨23*3^(20*n)*d,
    ((show Odd (23:ℕ) by decide).mul (show Odd (3:ℕ) by decide).pow).mul hd,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
  rw [(scale_peak_spec _).1,mul_add 8,(scale_peak_spec _).1,mul_add 20,pow_add,
    show 20*2^r = 10*2^(r+1) by rw [pow_succ]; ring,he]
  ring

theorem scale_next_shift (n r : ℕ) :
    ∃ u : ℕ, Odd u ∧ scaleNext (n+2^r) = scaleNext n + 2^r*u := by
  obtain ⟨u,hu,h⟩ := scale_peak_shift n r
  refine ⟨3*u,(show Odd (3:ℕ) by decide).mul hu,?_⟩
  unfold scaleNext
  rw [h,pow_succ',mul_assoc,shortcut_add_pair,Nat.odd_iff.mp (scale_peak_spec _).2]
  ring

end FormalDerivativeCollatz
