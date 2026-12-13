import FormalDerivativeRiemann.DedekindFreshPrime

/-! A prime above the inverse cutoff must stay in the ideal count.
All factorizations of its cofactor are still present below the cutoff. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField ArithmeticFunction Finset
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

theorem fresh_prime_transfer {p U m : ℕ} (hp : p.Prime) (hu : U < p) (hm : ¬p ∣ m)
    (A : ArithmeticFunction ℂ) (a : ℂ)
    (hA : ∀ j, j ∣ m → A (p*j) = a * A j) :
    (inversePrefix K U * A) (p*m) = a * (inversePrefix K U * A) m := by
  rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,
    split_prime_fiber hp hm (fun i j => inversePrefix K U i * A j)]
  have h0 : (∑ x ∈ m.divisorsAntidiagonal, inversePrefix K U (p*x.1) * A x.2) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hi := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
    have hpi := hu.trans_le (Nat.le_mul_of_pos_right p hi)
    simp [inversePrefix_apply,hpi.not_ge]
  rw [h0,zero_add,Finset.mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [hA _ (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1,mul_left_comm]

theorem inner_prefix_exact {U m : ℕ} (hm : m ≤ U) :
    (inversePrefix K U * normCount K) m = if m = 1 then 1 else 0 := by
  calc
    _ = (normInverse K * normCount K) m := by
      rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
      refine sum_congr rfl fun x hx => ?_
      have h := Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hx)
      rw [inversePrefix_apply,ite_eq_left ((Nat.le_of_dvd (Nat.pos_of_ne_zero h.2) h.1).trans hm)]
    _ = _ := by rw [(normCount_inverse K).2]; simp [ArithmeticFunction.one_apply]

theorem inner_prime_cancellation {p U m : ℕ} (hp : p.Prime) (hu : U < p) (hm : m ≤ U) :
    (inversePrefix K U * normCount K) (p*m) = if m = 1 then normCount K p else 0 := by
  by_cases h : m = 0
  · simp [h]
  have hd : ¬p ∣ m := fun hd => (hm.trans_lt hu).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  rw [fresh_prime_transfer K hp hu hd _ (normCount K p)
    (fun _ hj => normCount_fresh_prime K hp (fun h' => hd (h'.trans hj))),inner_prefix_exact K hm]
  split <;> simp

theorem outer_prime_survivor {p U m : ℕ} (hp : p.Prime) (hu : U < p) (hm : m ≤ U) :
    (inversePrefix K U * (inversePrefix K U * normCount K)) (p*m) =
      normCount K p * normInverse K m := by
  by_cases h : m = 0
  · simp [h]
  have hd : ¬p ∣ m := fun hd => (hm.trans_lt hu).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hd)
  rw [fresh_prime_transfer K hp hu hd _ (normCount K p) (fun j hj => by
    have hj' := (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hj).trans hm
    rw [inner_prime_cancellation K hp hu hj',inner_prefix_exact K hj']
    split <;> simp)]
  congr 1
  have he := inversePrefix_reconstruct K (U := U) (n := m) (by
    have : U+1 ≤ (U+1)^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega)
  rw [inversePrefix_apply,ite_eq_left hm] at he
  linear_combination he

end FormalDerivativeRiemann.Dedekind
