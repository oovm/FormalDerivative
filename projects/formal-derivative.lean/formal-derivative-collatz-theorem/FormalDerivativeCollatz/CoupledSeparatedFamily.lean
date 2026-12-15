import FormalDerivativeCollatz.CoupledSeparatedExample

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem separated_lift {n t : ℕ} (hs : separatedPrefix n t)
    (hb : ∀ j ≤ t, 2^j ≤ 3^oddSteps j n) (d : ℕ) : separatedPrefix (n+2^t*d) t := by
  constructor
  · intro i
    have hi : i.val ≤ t := Nat.le_of_lt_succ i.isLt
    rw [(row_prefix_shift n d t i.val hi).2]
    apply Nat.add_le_add (hs.1 i)
    refine le_trans ?_ (Nat.mul_le_mul_right _ (hb _ hi))
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hi]
  · have hw (j : ℕ) (hj : j < t) :
        shortcut^[j] (n+2^t*d) % 2 = shortcut^[j] n % 2 :=
      congrArg Fin.val (congrFun (inputWord_lift t n d) ⟨j,hj⟩)
    intro i hi
    rw [hw i.val i.isLt,hw _ hi]
    exact hs.2 i hi

def separatedMain (d : ℕ) := 76570065915+2^37*d
def separatedSource (d : ℕ) := 19142516479+2^35*d

theorem separated_family (d : ℕ) :
    let n := separatedMain d
    let v := separatedSource d
    0 < v ∧ v < n ∧ 4*v = n+1 ∧ separatedPrefix n 37 ∧
    oddSteps 37 n = 24 ∧ oddSteps 35 v = 24 ∧
    shortcut^[37] n = shortcut^[35] v := by
  intro n v
  obtain ⟨hs,ha,hb,h₁,h₂,hl,hr⟩ := separated_collision
  have hm (j : ℕ) (hj : j ≤ 37) : 2^j ≤ 3^oddSteps j 76570065915 := by
    rcases hj.eq_or_lt with h|h
    · rwa [h,ha]
    exact hl ⟨j,h⟩
  have hx : 4*v = n+1 := by unfold n v separatedMain separatedSource; ring
  have hv : 0 < v := by unfold v separatedSource; positivity
  refine ⟨hv,by omega,hx,separated_lift hs hm d,?_,?_,?_⟩
  · exact (shortcut_lift _ _ _).1.trans ha
  · exact (shortcut_lift _ _ _).1.trans hb
  · unfold n v separatedMain separatedSource
    rw [(shortcut_lift _ _ _).2,(shortcut_lift _ _ _).2,ha,hb,h₁,h₂]

end FormalDerivativeCollatz.Coupling
