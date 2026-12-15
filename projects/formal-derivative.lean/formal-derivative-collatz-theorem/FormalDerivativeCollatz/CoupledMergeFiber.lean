import FormalDerivativeCollatz.CoupledMergeWeights

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- All antecedents of a fixed target at a fixed time, without counting paths. -/
def mergeFiber : ℕ → ℕ → Finset ℕ
  | 0, y => {y}
  | k+1, y => mergeFiber k (2*y) ∪
      if y%3 = 2 then mergeFiber k (mergeParent y) else ∅

theorem mem_mergeFiber (k x y : ℕ) : x ∈ mergeFiber k y ↔ shortcut^[k] x = y := by
  induction k generalizing y with
  | zero => simp [mergeFiber]
  | succ k ih =>
    rw [mergeFiber,mem_union,ih,iterate_succ_apply']
    by_cases he : y%3 = 2
    · simp only [he,↓reduceIte,ih]
      constructor
      · rintro (h|h)
        · rw [h]; simp [shortcut]
        · have ho : mergeParent y % 2 ≠ 0 := by unfold mergeParent; omega
          rw [h,shortcut,if_neg ho]
          unfold mergeParent
          omega
      · intro h
        exact (mergeParent_cases h).imp_right And.right
    · simp only [he,↓reduceIte,notMem_empty,or_false]
      constructor
      · intro h; rw [h]; simp [shortcut]
      · intro h; exact (mergeParent_cases h).resolve_right (fun hc => he hc.1)

def mergeMass (k y : ℕ) := ∑ x ∈ mergeFiber k y, mergeWeight x

theorem mergeMass_bound (k y : ℕ) :
    100^k * mergeMass k y ≤ 141^k * mergeWeight y := by
  induction k generalizing y with
  | zero => simp [mergeMass,mergeFiber]
  | succ k ih =>
    have hm : mergeMass (k+1) y ≤ mergeMass k (2*y) +
        if y%3 = 2 then mergeMass k (mergeParent y) else 0 := by
      unfold mergeMass
      rw [mergeFiber]
      split
      · exact le_of_le_of_eq (Nat.le_add_right _ _) sum_union_inter
      · simp
    have ho : 100^k * (if y%3 = 2 then mergeMass k (mergeParent y) else 0) ≤
        141^k * (if y%3 = 2 then mergeWeight (mergeParent y) else 0) := by
      split
      · exact ih _
      · simp
    calc
      _ = 100 * (100^k * mergeMass (k+1) y) := by ring
      _ ≤ 100 * (141^k * mergeWeight (2*y) +
          141^k * (if y%3 = 2 then mergeWeight (mergeParent y) else 0)) := by
        apply Nat.mul_le_mul_left
        refine (Nat.mul_le_mul_left _ hm).trans ?_
        rw [mul_add]
        exact Nat.add_le_add (ih _) ho
      _ = 141^k * (100 * (mergeWeight (2*y) +
          if y%3 = 2 then mergeWeight (mergeParent y) else 0)) := by ring
      _ ≤ 141^k * (141 * mergeWeight y) := Nat.mul_le_mul_left _ (mergeWeight_step y)
      _ = _ := by ring

theorem mergeFiber_bound (k y : ℕ) :
    100^k * (mergeFiber k y).card ≤ 141^k * 1000 := by
  have hc : (mergeFiber k y).card ≤ mergeMass k y := by
    simpa [mergeMass] using sum_le_sum (s := mergeFiber k y) (fun x _ => (mergeWeight_bounds x).1)
  exact (Nat.mul_le_mul_left _ hc).trans ((mergeMass_bound k y).trans
    (Nat.mul_le_mul_left _ (mergeWeight_bounds y).2))

theorem mergeFiber_square (k y : ℕ) : (mergeFiber k y).card^2 ≤ 2^k*1000^2 := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (100^k)^2)
  calc
    _ = (100^k * (mergeFiber k y).card)^2 := (mul_pow ..).symm
    _ ≤ (141^k * 1000)^2 := Nat.pow_le_pow_left (mergeFiber_bound k y) _
    _ = (141^2)^k * 1000^2 := by rw [mul_pow,← pow_mul,Nat.mul_comm k, pow_mul]
    _ ≤ (2 * 100^2)^k * 1000^2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left merge_weight_sqrt.le k)
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm 2 k,pow_mul]; ring

end FormalDerivativeCollatz.Coupling
