import FormalDerivativeCollatz.OddPhase
import FormalDerivativeCollatz.TailMinimum
import FormalDerivativeCollatz.BoundedGaps

/-! A single orbit above H supplies every prescribed phase in a bounded
height range. All subsequent ordinary iterates still lie above H. -/

namespace FormalDerivativeCollatz

open Function Filter
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {x a : ℕ → ℕ}

theorem odd_orbit_doubling_bound (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (j : ℕ) : x j ≤ 2^j*x 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hm := (shortcut_odd_run (ho j) (h j) (ho _)).1
    have hx := Nat.mul_le_mul_right (x (j+1)) (Nat.le_self_pow hm.ne' 2)
    rw [h j] at hx
    have := Nat.odd_iff.mp (ho j)
    rw [pow_succ',mul_assoc]
    omega

theorem odd_phase_above_floor (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) {q H : ℕ} (hq : RotationDenominator q)
    (hH : q^2 ≤ H) (hf : ∀ j, H ≤ x j) (θ : ℝ) :
    ∃ i < q, PhaseWindow q θ (x i) ∧ x i ≤ 2^i*x 0 ∧
      ∀ j, H ≤ ordinary^[j] (x i) := by
  obtain ⟨i,hi,hw⟩ := high_odd_phase_hit h ho hq (fun j _ => hH.trans (hf j)) θ
  refine ⟨i,hi,hw,odd_orbit_doubling_bound h ho i,?_⟩
  exact odd_floor_ordinary (x := fun t => x (i+t)) (a := fun t => a (i+t))
    (fun t => by rw [← add_assoc]; exact h _) (fun _ => ho _) (fun _ => hf _)

theorem escaping_phase_band (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {q H : ℕ} (hq : RotationDenominator q)
    (hH : q^2 ≤ H) (hs : x 0 < H) :
    ∃ t : ℕ, H ≤ x t ∧ 2*x t < 3*H ∧ ∀ θ : ℝ, ∃ i < q,
      PhaseWindow q θ (x (t+i)) ∧ H ≤ x (t+i) ∧ x (t+i) < 2^q*H ∧
      x (t+i)%3 ≠ 0 ∧ ∀ j, H ≤ ordinary^[j] (x (t+i)) := by
  obtain ⟨t,hl,hu,ht,hfloor⟩ := escape_tail_minimum h ho hi hs
  have he : ∀ i, 2^a (t+i)*x (t+(i+1)) = 3*x (t+i)+1 :=
    fun i => by rw [← add_assoc]; exact h _
  have hf : ∀ i, H ≤ x (t+i) := by
    intro i
    obtain ⟨k,hk⟩ := ordinary_reaches_odd (x := fun u => x (t+u))
      (a := fun u => a (t+u)) he (fun _ => ho _) i
    rw [← hk]
    exact hl.trans (hfloor k)
  refine ⟨t,hl,hu,fun θ => ?_⟩
  obtain ⟨i,hi,hw,hb,hf'⟩ := odd_phase_above_floor (x := fun u => x (t+u))
    (a := fun u => a (t+u)) he (fun _ => ho _) hq hH hf θ
  refine ⟨i,hi,hw,hf i,hb.trans_lt ?_,?_,hf'⟩
  · calc
      _ < 2^i*(2*H) := Nat.mul_lt_mul_of_pos_left (by simp; omega) (by positivity)
      _ = 2^(i+1)*H := by rw [pow_succ,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi)
  · cases i with
    | zero => exact ht
    | succ i => rw [← add_assoc]; exact odd_successor_unit h _

def PhaseBandTest (q H : ℕ) (θ : ℝ) : Prop :=
  ∀ n : ℕ, Odd n → n%3 ≠ 0 → H ≤ n → n < 2^q*H → PhaseWindow q θ n →
    ∃ j : ℕ, ordinary^[j] n < H

theorem no_escape_of_phase_bands
    (hp : ∀ B : ℕ, ∃ q H : ℕ, RotationDenominator q ∧ q^2 ≤ H ∧ B < H ∧
      ∃ θ : ℝ, PhaseBandTest q H θ) : NoSummableEscape := by
  intro x a h ho hs
  have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
  obtain ⟨q,H,hq,hH,hB,θ,ht⟩ := hp (x 0)
  obtain ⟨t,_,_,hw⟩ := escaping_phase_band h ho hi hq hH hB
  obtain ⟨i,_,hf,hl,hu,hm,hy⟩ := hw θ
  obtain ⟨j,hj⟩ := ht _ (ho _) hm hl hu hf
  exact hj.not_ge (hy j)

end FormalDerivativeCollatz
