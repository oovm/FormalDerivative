import FormalDerivativeCollatz.CoupledSlopeOrder

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- All relative log slopes of positive sources meeting the reference orbit. -/
def meetGains (x : ℕ) : Set ℝ :=
  {d | ∃ y t s : ℕ, 0 < y ∧ shortcut^[t] x = shortcut^[s] y ∧ gain y s - gain x t = d}

theorem meetGains_zero {x : ℕ} (hx : 0 < x) : 0 ∈ meetGains x :=
  ⟨x, 0, 0, hx, rfl, sub_self _⟩

/-- No injectivity hypothesis on the competing source is needed. -/
theorem gain_source_bound {x y t s p : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hi : Injective (fun r : ℕ => shortcut^[r] x))
    (hf : ∀ j < t, 32^p ≤ shortcut^[j] x) (h : shortcut^[t] x = shortcut^[s] y) :
    log y + (gain y s - gain x t) ≤ log x + joinError p := by
  rw [← clockForm_eq_gain, meet_error_balance h]
  linarith [pathError_tail hx (hi.injOn (s := Set.Iio t)) hf, (pathError_between hy s).1]

/-- Even below the reference slope, every fixed positive ratio cuts out
only finitely many distinct scores. The crossing time is unrestricted. -/
theorem meetGains_finite_above {x : ℕ} (hx : 0 < x)
    (hi : Injective (fun r : ℕ => shortcut^[r] x)) (c : ℝ) :
    (meetGains x ∩ Set.Ici c).Finite := by
  let B := ⌈exp (log x + joinError 0 - c)⌉₊
  let scores := fun y : ℕ => {d : ℝ | ∃ t s : ℕ, shortcut^[t] x = shortcut^[s] y ∧
    gain y s - gain x t = d}
  have hs (y : ℕ) : (scores y).Subsingleton := by
    rintro _ ⟨t, s, h, rfl⟩ _ ⟨i, j, k, rfl⟩
    exact gain_meet_unique hi h k
  apply ((Set.finite_Iic B).biUnion (fun y _ => (hs y).finite)).subset
  rintro d ⟨⟨y, t, s, hy, h, rfl⟩, hc⟩
  change c ≤ gain y s - gain x t at hc
  have hf : ∀ j < t, 32^0 ≤ shortcut^[j] x := by
    intro j _
    simpa using (show 1 ≤ shortcut^[j] x from shortcut_pos_iterate hx j)
  have hb : (y : ℝ) ≤ exp (log x + joinError 0 - c) := by
    apply (log_le_iff_le_exp (by positivity : (0:ℝ) < y)).mp
    linarith [gain_source_bound hx hy hi hf h]
  have hn : y ≤ B := by exact_mod_cast hb.trans (Nat.le_ceil _)
  exact Set.mem_biUnion (Set.mem_Iic.mpr hn) ⟨t, s, h, rfl⟩

end FormalDerivativeCollatz.Coupling
