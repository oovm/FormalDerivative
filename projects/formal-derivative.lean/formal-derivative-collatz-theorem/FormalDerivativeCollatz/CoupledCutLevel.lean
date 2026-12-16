import FormalDerivativeCollatz.CoupledCutReflection

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {i d m k : ℕ}

/-- Keep the integer lift specified by the actual valuations. -/
theorem cut_level (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (hp : ∀ j, 0 < x j)
    (i d : ℕ) : lagLevel x i d =
      binaryPhase (x (i+d)) - binaryPhase (x i) + ↑(∑ j ∈ range d, a (i+j)) := by
  unfold lagLevel
  simp_rw [fun j => lag_error_step (hp (i+j+1)) (h (i+j))]
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sum]
  have he := sum_range_sub (fun j => binaryPhase (x (i+j))) d
  simp only [Nat.add_zero, ← Nat.add_assoc] at he
  rw [he]
  ring

theorem cut_phase_three {v : ℕ} (hv : 0 < v) (m : ℕ) :
    binaryPhase (3^m*v) = m*binaryAngle + binaryPhase v := by
  unfold binaryPhase binaryAngle
  push_cast
  rw [log_mul (by positivity) (by positivity),log_pow]
  ring

/-- The discrete stopping test and the error budget use the same
    starting time, the same truncation and the same integer lift. -/
theorem cut_iff_credit (h : ∀ j, 2^a j*x (j+1) = 3*x j+1) (hp : ∀ j, 0 < x j)
    (hm : 0 < m) (hd : m ≤ d) :
    (2^k*x (i+d) < x i ∧
      keepsCut (fun j => x (i+j)) (fun j => a (i+j)) (x (i+d)) k m) ↔
    lagCredit x i d m ((↑(∑ j ∈ range d, a (i+j)) : ℤ) - k) := by
  have hy := hp (i+d)
  have hx := hp (i+m)
  have hz : 0 < 3*x (i+d)+1 := by omega
  have hu : 0 < (2:ℕ)^k*(3*x (i+d)+1) := by positivity
  have hv : 0 < (2:ℕ)^(∑ j ∈ range m, a (i+j))*x (i+m) := by positivity
  unfold keepsCut lagCredit
  rw [and_iff_right hm,and_iff_right hd,← lag_binary_lt (by positivity) (hp i),
    lag_binary_scaled hy,← not_lt,← lag_binary_lt (by positivity) (by positivity),
    not_lt,cut_phase_three hu,lag_binary_scaled hz]
  have he := cut_phase_three hv 1
  rw [pow_one,Nat.cast_one,one_mul,lag_binary_scaled hx] at he
  rw [he,cut_level h hp]
  push_cast
  have ha := lag_tail_level x i d
  have hb := lag_tail_level x i m
  rw [cut_level h hp] at ha hb
  push_cast at ha hb
  have hc := lag_tail_step x (i+d)
  unfold lagError at hc
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith only [ha,hb,hc,hl,hr]

end FormalDerivativeCollatz.Coupling
