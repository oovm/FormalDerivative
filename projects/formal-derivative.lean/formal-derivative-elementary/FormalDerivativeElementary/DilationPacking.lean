module

public import FormalDerivativeElementary.DilationFloor
import Mathlib.Tactic

public section

/-! Ordered disjoint intervals in one scale have a finite multiplicative budget for a common surviving point in each interval. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem dilation_packing {m : ℕ} (hm : 0 < m) {n T : ℝ} (hn : 0 < n) (hT : 1 ≤ T)
    (x y : Fin m → ℝ) (hx : ∀ i, n ≤ 6*x i) (hy : ∀ i, y i ≤ 2*n)
    (hgap : ∀ i j, i < j → y i ≤ x j) (hcore : ∀ i, T*x i < y i) :
    T^m < 12 := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have step (k : ℕ) (i : Fin m) (hi : k ≤ i.val) : T^k * n ≤ 6*x i := by
    induction k generalizing i with
    | zero => simpa using hx i
    | succ k ih =>
      let j : Fin m := ⟨k,by omega⟩
      have h := mul_le_mul_of_nonneg_left (ih j le_rfl) ht.le
      have h' := (hcore j).trans_le (hgap j i (show k < i.val by omega))
      rw [pow_succ']
      linarith only [h,h']
  let i : Fin m := ⟨m-1,by omega⟩
  have h := mul_le_mul_of_nonneg_left (step (m-1) i le_rfl) ht.le
  apply lt_of_mul_lt_mul_right _ hn.le
  have he : T^m = T * T^(m-1) := by
    simpa only [Nat.sub_add_cancel hm] using pow_succ' T (m-1)
  rw [he]
  linarith only [h,hcore i,hy i]

end FormalDerivativeElementary
