import FormalDerivativeCollatz.CoupledLateBalance

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

/-- The threshold includes the last output. Only the earlier inputs pay for the meeting. -/
theorem meet_same_time_drop {x y t H : ℕ} (hx : 0 < x) (hxy : x < y)
    (hc : y ≤ 2*x) (hh : 0 < H) (hs : t*y < H*(y-x))
    (he : shortcut^[t] x = shortcut^[t] y) :
    (∃ j < t, shortcut^[j] x < H) ∨ (∃ j < t, shortcut^[j] y < H) := by
  by_contra! hn
  exact hs.not_ge (meet_same_time_floor hx hxy hc hh he hn.1 hn.2)

theorem meet_below_clock {x y l m H : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (hh : 0 < H) (he : shortcut^[l] x = shortcut^[m] y)
    (ha : ∀ j < l, H ≤ shortcut^[j] x) (hb : ∀ j < m, H ≤ shortcut^[j] y) :
    |clockForm x y l m| ≤ ((y:ℝ)-x)/x + (max l m:ℕ)/(3*(H:ℝ)) := by
  have hy := hx.trans_le hxy
  have h := meet_clock_bound hx hy he
    ((pathError_high hh hx ha).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_max_left l m)) (by positivity)))
    ((pathError_high hh hy hb).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_max_right l m)) (by positivity)))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (log_le_log (by positivity) (by exact_mod_cast hxy : (x:ℝ) ≤ y)))] at h
  exact h.trans (add_le_add_left (log_width hx hxy).2 _)

theorem meet_above_floor {x y l m p : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (he : shortcut^[l] x = shortcut^[m] y)
    (ha : ∀ j < l, 32^p ≤ shortcut^[j] x) (hb : ∀ j < m, 32^p ≤ shortcut^[j] y)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio l))
    (hj : Set.InjOn (fun j => shortcut^[j] y) (Set.Iio m)) :
    |clockForm x y l m| ≤ ((y:ℝ)-x)/x + joinError p := by
  have h := meet_clock_bound hx (hx.trans_le hxy) he
    (pathError_tail hx hi ha) (pathError_tail (hx.trans_le hxy) hj hb)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (log_le_log (by positivity) (by exact_mod_cast hxy : (x:ℝ) ≤ y)))] at h
  exact h.trans (add_le_add_left (log_width hx hxy).2 _)

theorem meet_no_cycle_needed {x y l m : ℕ} (he : shortcut^[l] x = shortcut^[m] y)
    (hfirst : ∀ a ≤ l, ∀ b ≤ m, shortcut^[a] x = shortcut^[b] y → l+m ≤ a+b) :
    Set.InjOn (fun j => shortcut^[j] x) (Set.Iio l) ∧
    Set.InjOn (fun j => shortcut^[j] y) (Set.Iio m) := by
  have aux {u v i j : ℕ} (eq : shortcut^[i] u = shortcut^[j] v)
      (hf : ∀ a ≤ i, shortcut^[a] u = shortcut^[j] v → i ≤ a) :
      Set.InjOn (fun a => shortcut^[a] u) (Set.Iio i) := by
    have hne : ∀ a b : ℕ, a < b → b < i → shortcut^[a] u ≠ shortcut^[b] u := by
      intro a b hab hbi e
      have ht : shortcut^[i-b+a] u = shortcut^[j] v := by
        rw [iterate_add_apply,e,← iterate_add_apply,Nat.sub_add_cancel hbi.le,eq]
      have := hf _ (by omega) ht
      omega
    intro a ha b hb h
    exact le_antisymm (le_of_not_gt (fun e => hne b a e ha h.symm))
      (le_of_not_gt (fun e => hne a b e hb h))
  exact ⟨aux he (fun a ha e => by have := hfirst a ha m le_rfl e; omega),
    aux he.symm (fun b hb e => by have := hfirst l le_rfl b hb e.symm; omega)⟩

end FormalDerivativeCollatz.Coupling
