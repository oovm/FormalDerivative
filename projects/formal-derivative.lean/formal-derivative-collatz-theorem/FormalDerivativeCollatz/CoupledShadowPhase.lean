import FormalDerivativeCollatz.CoupledShadowWitness

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def InFive (d : ℕ) : Prop := d = 5 ∨ d = 7 ∨ d = 10

theorem five_next {d : ℕ} (hd : InFive d) : InFive (shadowNext d) ∧ shadowNext^[3] d = d := by
  rcases hd with rfl|rfl|rfl <;> simp [InFive,shadowNext,iterate_succ_apply]

theorem five_iterate {d : ℕ} (hd : InFive d) (i : ℕ) : InFive (shadowNext^[i] d) := by
  induction i with
  | zero => exact hd
  | succ i ih => rw [iterate_succ_apply']; exact (five_next ih).1

theorem five_cancel {d f t : ℕ} (hd : InFive d) (hf : InFive f)
    (he : shadowNext^[t] d = shadowNext^[t] f) : d = f := by
  induction t with
  | zero => exact he
  | succ t ih =>
    apply ih
    have ha := (five_next (five_iterate hd t)).2
    have hb := (five_next (five_iterate hf t)).2
    rw [iterate_succ_apply',iterate_succ_apply'] at he
    rw [iterate_succ_apply,he] at ha
    rw [iterate_succ_apply] at hb
    exact ha.symm.trans hb

theorem five_floor {d t : ℕ} (h : InFive (shadowNext^[t] d)) : 5 ≤ d := by
  induction t generalizing d with
  | zero => change InFive d at h; unfold InFive at h; omega
  | succ t ih =>
    rw [iterate_succ_apply] at h
    have := ih h
    unfold shadowNext at this
    split at this <;> omega

theorem five_late {d j t : ℕ} (h : shadowNext^[t+j] d = shadowNext^[t] 5)
    (hn : shadowNext^[j] d ≠ 5) : ¬ InFive d := by
  intro hd
  rw [iterate_add_apply] at h
  exact hn (five_cancel (five_iterate hd j) (Or.inl rfl) h)

end FormalDerivativeCollatz.Coupling
