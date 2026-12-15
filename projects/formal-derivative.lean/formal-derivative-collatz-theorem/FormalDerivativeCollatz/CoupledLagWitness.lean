import FormalDerivativeCollatz.CoupledLagSplit
import FormalDerivativeCollatz.FineRepeat

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

set_option maxHeartbeats 1800000

/-- 在同一分支的两端分别减去 A/d 与 B/d 后恰好按偏导传递。
末端不能等于真实轨道值，否则二进整除会变成对零的整除。 -/
def LagWitness (x l : ℕ) (d A B : ℤ) : Prop :=
  d ≠ 0 ∧ d * (fineOffset l x : ℤ) = 2^l * B - 3^oddSteps l x * A ∧
    d * (shortcut^[l] x : ℤ) ≠ B

theorem lagWitness_transport {x l : ℕ} {d A B : ℤ} (hw : LagWitness x l d A B) :
    (2:ℤ)^l * (d * (shortcut^[l] x : ℤ) - B) =
      3^oddSteps l x * (d * (x:ℤ) - A) := by
  have hf : (2:ℤ)^l * (shortcut^[l] x : ℤ) =
      3^oddSteps l x * (x:ℤ) + fineOffset l x := by exact_mod_cast fine_affine l x
  linear_combination d * hf + hw.2.1

theorem repeated_lag_odds {x r m : ℕ} (hw : RepeatedParity x r m) :
    oddSteps (m*r) x = m * oddSteps r x := by
  induction m with
  | zero => simp [oddSteps]
  | succ m ih =>
    have prev := ih (fun j hj => hw j (by omega))
    rw [Nat.succ_mul,oddSteps_concat,prev,(fine_same_word (hw m (by omega))).1,Nat.succ_mul]

theorem repeated_lag_witness {x r m : ℕ} (hr : 0 < r)
    (hw : RepeatedParity x r m) (hn : shortcut^[r] x ≠ x) :
    LagWitness x (m*r) ((3:ℤ)^oddSteps r x - 2^r)
      (-(fineOffset r x : ℤ)) (-(fineOffset r x : ℤ)) := by
  have hd : (3:ℤ)^oddSteps r x - 2^r ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh : (3:ℕ)^oddSteps r x = 2^r := by exact_mod_cast he
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hm := congrArg (fun z : ℕ => z % 2) hh
    simp [ha,pow_succ 2 a,Nat.mul_mod,Nat.pow_mod] at hm
  have ht := hw.transport
  rw [← repeated_lag_odds hw] at ht
  unfold fineCentered at ht
  have hf : (2:ℤ)^(m*r) * (shortcut^[m*r] x : ℤ) =
      3^oddSteps (m*r) x * (x:ℤ) + fineOffset (m*r) x := by
    exact_mod_cast fine_affine (m*r) x
  refine ⟨hd,?_,?_⟩
  · linear_combination ht - ((3:ℤ)^oddSteps r x - 2^r) * hf
  intro he
  apply hw.endpoint_ne hn
  unfold fineCentered
  rw [he,neg_add_cancel]

/-- 在末块前允许任意间隔。两端有理数不同也保留整除与非零性。 -/
theorem lagWitness_after_gap {x g l : ℕ} {d A B : ℤ}
    (hw : LagWitness (shortcut^[g] x) l d A B) :
    ∃ W : ℤ, W ≠ 0 ∧ (2:ℤ)^(g+l) ∣ W ∧
      W = 3^oddSteps l (shortcut^[g] x) *
        (d * (3^oddSteps g x * (x:ℤ) + fineOffset g x) - 2^g * A) := by
  have hf : (2:ℤ)^g * (shortcut^[g] x : ℤ) =
      3^oddSteps g x * (x:ℤ) + fineOffset g x := by exact_mod_cast fine_affine g x
  refine ⟨(2:ℤ)^(g+l) * (d * (shortcut^[l] (shortcut^[g] x) : ℤ) - B),
    mul_ne_zero (by positivity) (sub_ne_zero.mpr hw.2.2), dvd_mul_right _ _, ?_⟩
  rw [pow_add,mul_assoc,lagWitness_transport hw,← hf]
  ring

end FormalDerivativeCollatz.Coupling
