import FormalDerivativeCollatz.OrdinaryResidue

/-! While a shortcut orbit stays above a floor H, each true odd step
has multiplier at most (3*H+1)/(2*H). The first exit is retained. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem shortcut_floor_bound (H k n : ℕ) (h : ∀ j < k, H ≤ shortcut^[j] n) :
    H^oddSteps k n * (2^k * shortcut^[k] n) ≤ (3*H+1)^oddSteps k n * n := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    let v := shortcut^[k] n
    have hv : H ≤ v := h k (by omega)
    have ht : H^(v%2) * (2*shortcut v) ≤ (3*H+1)^(v%2) * v := by
      rw [twice_shortcut]
      rcases Nat.mod_two_eq_zero_or_one v with he|he
      · simp [he]
      · rw [he,pow_one,pow_one,pow_one]
        nlinarith
    have hi := ih (fun j hj => h j (by omega))
    rw [oddSteps_succ,iterate_succ_apply',pow_succ 2 k,pow_add,pow_add]
    calc
      _ = H^oddSteps k n * 2^k * (H^(v%2) * (2*shortcut v)) := by unfold v; ring
      _ ≤ H^oddSteps k n * 2^k * ((3*H+1)^(v%2) * v) := Nat.mul_le_mul_left _ ht
      _ = (3*H+1)^(v%2) * (H^oddSteps k n * (2^k * shortcut^[k] n)) := by
        unfold v; ring
      _ ≤ (3*H+1)^(v%2) * ((3*H+1)^oddSteps k n * n) := Nat.mul_le_mul_left _ hi
      _ = _ := by unfold v; ring

theorem ordinary_floor_or_decay {r n : ℕ} (ho : oddSteps (5*r+1) n ≤ 3*r) :
    ∃ d ≤ 8*r+1, ordinary^[d] n < 32 ∨ 2*32^r*ordinary^[d] n ≤ 28^r*n := by
  let k := 5*r+1
  have hm : Monotone (fun j => oddSteps j n) :=
    monotone_nat_of_le_succ (fun t => by rw [oddSteps_succ]; omega)
  by_cases hf : ∀ j < k, 32 ≤ shortcut^[j] n
  · refine ⟨k + oddSteps k n,by unfold k; omega,Or.inr ?_⟩
    rw [(shortcut_ordinary_counts n k).1]
    have hb := shortcut_floor_bound 32 k n hf
    change 32^oddSteps k n * (2^k * shortcut^[k] n) ≤ 97^oddSteps k n * n at hb
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (show oddSteps k n ≤ 3*r from ho)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 32^(3*r) by positivity)
    calc
      _ = 32^a * (32^oddSteps k n * (2^k * shortcut^[k] n)) := by
        rw [ha,pow_add,show 2^k = 2*32^r by unfold k; rw [pow_succ',pow_mul]; rfl]
        ring
      _ ≤ 97^a * (97^oddSteps k n * n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) a) hb
      _ = (97^3)^r*n := by rw [← pow_mul,ha,pow_add]; ring
      _ ≤ (32^3*28)^r*n := Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by decide) r)
      _ = _ := by rw [mul_pow,← pow_mul]; ring
  · push Not at hf
    obtain ⟨j,hj,hv⟩ := hf
    have hj' : oddSteps j n ≤ 3*r := (hm hj.le).trans ho
    refine ⟨j + oddSteps j n,by unfold k at hj; omega,Or.inl ?_⟩
    rw [(shortcut_ordinary_counts n j).1]
    exact hv

end FormalDerivativeCollatz
