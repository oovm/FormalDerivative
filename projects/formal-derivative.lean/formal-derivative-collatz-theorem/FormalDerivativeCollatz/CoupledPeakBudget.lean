import FormalDerivativeCollatz.CoupledPeakRows

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem inputWord_eq_iff {m x y : ℕ} :
    inputWord m x = inputWord m y ↔ x ≡ y [MOD 2^m] := by
  constructor
  · intro h
    exact parity_word_mod (fun i hi => congrArg Fin.val (congrFun h ⟨i,hi⟩))
  · intro h
    have he (z : ℕ) : inputWord m z = inputWord m (z%2^m) := by
      have := inputWord_lift m (z%2^m) (z/2^m)
      rwa [Nat.mod_add_div] at this
    rw [he x,he y,show x%2^m = y%2^m from h]

/-- Preserving the first s right inputs is exactly preserving the first s left inputs. -/
theorem word_prefix_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (A s : ℕ) :
    inputWord s (3^A*x-1) = inputWord s (3^A*y-1) ↔ inputWord s x = inputWord s y := by
  rw [inputWord_eq_iff,inputWord_eq_iff]
  have hx' : 0 < 3^A*x := by positivity
  have hy' : 0 < 3^A*y := by positivity
  constructor
  · intro h
    have g := h.add_right 1
    rw [Nat.sub_add_cancel hx',Nat.sub_add_cancel hy'] at g
    exact Nat.ModEq.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left s).pow_right A) g
  · intro h
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hx',Nat.sub_add_cancel hy']
    exact h.mul_left _

theorem word_count_eq {x y m : ℕ} (h : inputWord m x = inputWord m y) :
    oddSteps m x = oddSteps m y := by
  have aux (k : ℕ) (hk : k ≤ m) : oddSteps k x = oddSteps k y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have he : shortcut^[k] x % 2 = shortcut^[k] y % 2 :=
        congrArg Fin.val (congrFun h ⟨k,hk⟩)
      rw [oddSteps_succ,oddSteps_succ,ih (by omega),he]
  exact aux m le_rfl

theorem necessary_word_budget {A m t q : ℕ} (hm : m ≤ t)
    (h : ∀ f : Fin m → Fin 2, ∃ w : ℕ, 0 < w ∧ inputWord m (3^A*w-1) = f ∧
      oddSteps t w = q) : m ≤ q ∧ m+q ≤ t := by
  have aux (x : ℕ) (hx : 0 < x) : oddSteps m x ≤ q ∧ q ≤ oddSteps m x + (t-m) := by
    obtain ⟨w,hw,he,hq⟩ := h (inputWord m (3^A*x-1))
    have hc := word_count_eq ((word_prefix_iff hw hx A m).mp he)
    have hl (n j : ℕ) : oddSteps j n ≤ j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [oddSteps_succ]; omega
    have hg := hl (shortcut^[m] w) (t-m)
    have ht := oddSteps_concat w m (t-m)
    rw [Nat.add_sub_of_le hm,hq,hc] at ht
    omega
  by_cases h0 : m = 0
  · have hh := aux 1 (by decide)
    rw [h0,oddSteps] at hh
    omega
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < m by omega)
  rw [pow_zero] at hp
  have h₁ := (aux (2^m-1) (by omega)).1
  have h₂ := (aux (2^m*1) (by positivity)).2
  rw [(shifted_odd_run m (w := 1) (by omega : 2^m-1+1 = 2^m*1)).2] at h₁
  rw [oddSteps_even_run] at h₂
  omega

end FormalDerivativeCollatz.Coupling
