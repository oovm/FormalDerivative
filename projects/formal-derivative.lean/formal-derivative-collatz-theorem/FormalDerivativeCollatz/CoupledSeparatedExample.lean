import FormalDerivativeCollatz.CoupledMixedCost

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The obstruction is prior to descent and has no two consecutive even inputs. -/
def separatedPrefix (n t : ℕ) : Prop :=
  (∀ i : Fin (t+1), n ≤ shortcut^[i.val] n) ∧
    ∀ i : Fin t, i.val+1 < t → shortcut^[i.val] n % 2 = 0 →
      shortcut^[i.val+1] n % 2 = 1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem separated_collision :
    separatedPrefix 76570065915 37 ∧
    oddSteps 37 76570065915 = 24 ∧ oddSteps 35 19142516479 = 24 ∧
    shortcut^[37] 76570065915 = 157347299873 ∧ shortcut^[35] 19142516479 = 157347299873 ∧
    (∀ i : Fin 37, 2^i.val ≤ 3^oddSteps i.val 76570065915) ∧
    2^37 ≤ (3:ℕ)^24 := by
  unfold separatedPrefix
  decide +kernel

end FormalDerivativeCollatz.Coupling
