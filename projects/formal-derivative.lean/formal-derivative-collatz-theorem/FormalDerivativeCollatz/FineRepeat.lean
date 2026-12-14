import FormalDerivativeCollatz.FineCenter

/-! 真实轨道上反复出现同一个奇偶词时，清分母的平移量按纯倍率传递。 -/
namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false

def RepeatedParity (n r m : ℕ) : Prop :=
  ∀ j < m, ∀ i < r, shortcut^[i] (shortcut^[j*r] n) % 2 = shortcut^[i] n % 2

variable {n r m : ℕ}

theorem RepeatedParity.transport (hw : RepeatedParity n r m) :
    (2:ℤ)^(m*r) * fineCentered r n (shortcut^[m*r] n) =
      (3:ℤ)^(m * oddSteps r n) * fineCentered r n n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun j hj => hw j (by omega))
    have step := fineCentered_step (hw m (by omega))
    rw [Nat.succ_mul m r, Nat.add_comm (m*r) r, iterate_add_apply, pow_add,
      Nat.succ_mul m (oddSteps r n), pow_add]
    calc
      _ = (2:ℤ)^(m*r) * (2^r * fineCentered r n (shortcut^[r] (shortcut^[m*r] n))) := by ring
      _ = (3:ℤ)^oddSteps r n * (2^(m*r) * fineCentered r n (shortcut^[m*r] n)) := by
        rw [step]
        ring
      _ = _ := by rw [prev]; ring

theorem RepeatedParity.endpoint_ne (hw : RepeatedParity n r m)
    (hn : shortcut^[r] n ≠ n) :
    fineCentered r n (shortcut^[m*r] n) ≠ 0 := by
  intro he
  have hi := hw.transport
  rw [he, mul_zero, fineCentered_initial] at hi
  have hd : (shortcut^[r] n : ℤ) - n ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hn)
  exact (mul_ne_zero (by positivity) (mul_ne_zero (by positivity) hd)) hi.symm

/-- 只要求块内首返前的点互异，允许整个块的终点回到起点。 -/
theorem RepeatedParity.nonzero_multiple (hw : RepeatedParity n r m)
    (hr : 0 < r) (hm : 2 ≤ m)
    (hi : Set.InjOn (fun j => shortcut^[j] n) (Set.Iio (m*r))) :
    ∃ w : ℤ, w ≠ 0 ∧ (2:ℤ)^(m*r) ∣ w ∧
      w = (3:ℤ)^(m * oddSteps r n) * fineCentered r n n := by
  have hlt : r < m*r := by
    have := Nat.mul_le_mul_right r hm
    omega
  have hn : shortcut^[r] n ≠ n := by
    intro he
    have h0 : 0 < m*r := by omega
    have hz : r = 0 := hi (Set.mem_Iio.mpr hlt) (Set.mem_Iio.mpr h0) (by simpa using he)
    omega
  exact ⟨_, mul_ne_zero (by positivity : (2:ℤ)^(m*r) ≠ 0) (hw.endpoint_ne hn),
    dvd_mul_right _ _, hw.transport⟩

end FormalDerivativeCollatz
