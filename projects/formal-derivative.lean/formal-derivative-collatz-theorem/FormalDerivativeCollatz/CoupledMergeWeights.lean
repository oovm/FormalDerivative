import FormalDerivativeCollatz.CoupledBinaryWords

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Positive weights on *all* targets, including multiples of three and zero. -/
def mergeWeight (y : ℕ) : ℕ :=
  ([1,713,1000,1,692,508,1,362,970] : List ℕ)[y%9]?.getD 0

def mergeParent (y : ℕ) : ℕ := (2*y-1)/3

theorem mergeWeight_bounds (y : ℕ) : 1 ≤ mergeWeight y ∧ mergeWeight y ≤ 1000 := by
  have tab : ∀ r : Fin 9, 1 ≤ mergeWeight r.val ∧ mergeWeight r.val ≤ 1000 := by decide
  simpa [mergeWeight] using tab ⟨y%9,by omega⟩

theorem mergeWeight_step (y : ℕ) :
    100 * (mergeWeight (2*y) + if y%3 = 2 then mergeWeight (mergeParent y) else 0) ≤
      141 * mergeWeight y := by
  have tab : ∀ r : Fin 27,
      100 * (mergeWeight (2*r.val) + if r.val%3 = 2 then mergeWeight (mergeParent r.val) else 0) ≤
        141 * mergeWeight r.val := by decide +kernel
  have h := tab ⟨y%27,by omega⟩
  dsimp only at h
  rw [show y%27%3 = y%3 by omega] at h
  unfold mergeWeight mergeParent at h ⊢
  rw [show 2*(y%27)%9 = 2*y%9 by omega,show y%27%9 = y%9 by omega] at h
  by_cases he : y%3 = 2
  · rw [show (2*(y%27)-1)/3%9 = (2*y-1)/3%9 by omega] at h
    exact h
  · simpa only [if_neg he] using h

theorem mergeParent_cases {x y : ℕ} (h : shortcut x = y) :
    x = 2*y ∨ (y%3 = 2 ∧ x = mergeParent y) := by
  unfold shortcut at h
  unfold mergeParent
  split at h <;> omega

theorem merge_weight_sqrt : 141^2 < 2*100^2 := by decide

end FormalDerivativeCollatz.Coupling
