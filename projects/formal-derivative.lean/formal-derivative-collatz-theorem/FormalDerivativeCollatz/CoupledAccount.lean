import FormalDerivativeCollatz.CoupledReserve

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable def roof (H d : ℕ) : ℕ := ∑ i ∈ range H, charge i * min d (i+1)

theorem roof_curve (H d : ℕ) :
    roof H (d+2) + roof H d + (if d < H then charge d else 0) = 2*roof H (d+1) := by
  have h : (∑ i ∈ range H, if d = i then charge i else 0) =
      if d < H then charge d else 0 := by simp
  rw [← h]
  unfold roof
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm]
  by_cases he : d = i
  · subst i
    simp only [ite_true,min_eq_right (by omega : d+1 ≤ d+2),min_self,
      min_eq_left (by omega : d ≤ d+1)]
    ring
  rw [ite_eq_right he,add_zero,← mul_add]
  congr 1
  omega

noncomputable def account (H : ℕ) (s : Gap) : ℕ :=
  roof H s.1 + if s.1 < H then 2*joint s.1 s.2 else 0

theorem account_bound (H : ℕ) (s : Gap) : account H s ≤ 22*(H+1)*s.1 := by
  have hr : roof H s.1 ≤ 18*(H+1)*s.1 := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ (charge_budget H))
    rw [sum_mul]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (min_le_left _ _)
  have hj := joint_le s.1 s.2
  have hh := Nat.zero_le (H*s.1)
  unfold account
  split <;> nlinarith only [hr,hj,hh,Nat.zero_le s.1]

theorem account_drop (H d : ℕ) (e : ℤ) :
    account H (left (d+1,e)) + account H (right (d+1,e)) +
      (if d+1 < H then 2 else 0) ≤ 2*account H (d+1,e) := by
  by_cases he : e%2 = 0
  · have hj := joint_delay (show 0 < d+1 by omega) he
    simp only [account,left,right,he,ite_true]
    split <;> omega
  · have hr := roof_curve H d
    have hl := joint_fee (d+2) ((3*e+1)/2)
    have hu := joint_fee d ((e-3^d)/2)
    unfold charge at hr
    simp only [account,left,right,he,ite_false,show d+1+1 = d+2 by rfl]
    split_ifs at * <;> omega

end FormalDerivativeCollatz.Coupling
