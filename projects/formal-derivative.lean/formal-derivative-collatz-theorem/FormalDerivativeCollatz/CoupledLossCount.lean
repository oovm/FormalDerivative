import FormalDerivativeCollatz.CoupledMiddleLoss

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Both parity tests use the same new digit. In the second row the
    input increment is nine times the first, hence still an odd lift. -/
theorem joint_lifts (v k : ℕ) (hv : 0 < v) :
    (pairedLoss v (k+1) = pairedLoss v k ∧
      pairedLoss (2^k+v) (k+1) = pairedLoss v k + 2) ∨
    (pairedLoss v (k+1) = pairedLoss v k + 2 ∧
      pairedLoss (2^k+v) (k+1) = pairedLoss v k) ∨
    (pairedLoss v (k+1) = pairedLoss v k + 1 ∧
      pairedLoss (2^k+v) (k+1) = pairedLoss v k + 1) := by
  have he : 9*(2^k+v)-1 = 9*v-1+2^k*9 := by omega
  have h := shortcut_lift k (9*v-1) 9
  have ho : (3^oddSteps k (9*v-1))%2 = 1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  have hk : oddSteps k (9*v-1) ≤ k := by
    clear h he ho
    induction k with
    | zero => simp [oddSteps]
    | succ k ih => rw [oddSteps_succ]; omega
  unfold pairedLoss
  rw [he,oddSteps_succ k (9*v-1),oddSteps_succ k (9*v-1+2^k*9),h.1,h.2]
  rcases complementary_lifts k v with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    rw [h₁,h₂] <;> omega

def lossWeight (q k v : ℕ) := q^(2*k - pairedLoss v k)

theorem loss_at_most (k v : ℕ) : pairedLoss v k ≤ 2*k := by
  have h : oddSteps k v ≤ k := by
    induction k with
    | zero => simp [oddSteps]
    | succ k ih => rw [oddSteps_succ]; omega
  unfold pairedLoss
  omega

theorem loss_weight_pair (q k v : ℕ) (hv : 0 < v) :
    lossWeight q (k+1) v + lossWeight q (k+1) (2^k+v) ≤
      (q^2+1)*lossWeight q k v := by
  have h := loss_at_most k v
  have h₀ : 2*(k+1)-pairedLoss v k = 2*k-pairedLoss v k+2 := by omega
  have h₁ : 2*(k+1)-(pairedLoss v k+1) = 2*k-pairedLoss v k+1 := by omega
  have h₂ : 2*(k+1)-(pairedLoss v k+2) = 2*k-pairedLoss v k := by omega
  unfold lossWeight
  rcases joint_lifts v k hv with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb,h₀,h₂,pow_add]; exact le_of_eq (by ring)
  · rw [ha,hb,h₂,h₀,pow_add]; exact le_of_eq (by ring)
  · rw [ha,hb,h₁,pow_succ]
    have hh : 2*q ≤ q^2+1 := by nlinarith [sq_nonneg ((q:ℤ)-1)]
    calc
      _ = (2*q)*q^(2*k-pairedLoss v k) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hh

theorem loss_weight_sum (q k A : ℕ) (ha : 0 < A) :
    ∑ t ∈ range (2^k), lossWeight q k (A+t) ≤ (q^2+1)^k := by
  induction k with
  | zero => simp [lossWeight]
  | succ k ih =>
    rw [pow_succ 2 k,mul_two,sum_range_add,← sum_add_distrib,pow_succ']
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    rw [show A+(2^k+t) = 2^k+(A+t) by omega]
    exact loss_weight_pair _ _ _ (by omega)

theorem low_loss_count (q k A r : ℕ) (ha : 0 < A) (hq : 1 ≤ q) :
    ((range (2^k)).filter (fun t => pairedLoss (A+t) k ≤ r)).card * q^(2*k-r) ≤
      (q^2+1)^k := by
  let S := (range (2^k)).filter (fun t => pairedLoss (A+t) k ≤ r)
  calc
    _ = ∑ _t ∈ S, q^(2*k-r) := by simp [S]
    _ ≤ ∑ t ∈ S, lossWeight q k (A+t) := by
      apply sum_le_sum
      intro t ht
      have hh := (mem_filter.mp ht).2
      exact Nat.pow_le_pow_right hq (by omega)
    _ ≤ ∑ t ∈ range (2^k), lossWeight q k (A+t) :=
      sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := loss_weight_sum q k A ha

end FormalDerivativeCollatz.Coupling
