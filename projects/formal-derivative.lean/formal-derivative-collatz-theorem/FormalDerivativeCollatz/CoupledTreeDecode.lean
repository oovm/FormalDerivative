import FormalDerivativeCollatz.CoupledTreeGate

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Two side vertices outside the main orbit cannot lie on one forward
path, since each joins the main orbit at its next step. -/
theorem off_fork_label {x i j a b u : ℕ}
    (ho : shortcut^[i] x % 2 = 1)
    (hj : 3*shortcut^[j] x+1 ∉ Set.range (fun t : ℕ => shortcut^[t] x))
    (ha : shortcut^[a] u = 3*shortcut^[i] x+1)
    (hb : shortcut^[b] u = 3*shortcut^[j] x+1) : b ≤ a := by
  by_contra! hl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
  have he : shortcut (3*shortcut^[i] x+1) = shortcut (shortcut^[i] x) := by
    have aux (y : ℕ) (hy : y%2 = 1) : shortcut (3*y+1) = shortcut y := by
      unfold shortcut
      split <;> split <;> omega
    exact aux _ ho
  apply hj
  refine ⟨d+(i+1), ?_⟩
  rw [add_comm (a+1), iterate_add_apply, iterate_succ_apply', ha, he] at hb
  change shortcut^[d+(i+1)] x = _
  rw [iterate_add_apply, iterate_succ_apply', hb]

theorem off_fork_decode {x i j a b u v k n : ℕ}
    (h : Set.InjOn (fun t => shortcut^[t] x) (Set.Iio n))
    (hi : i+k < n) (hj : j+k < n)
    (hoi : shortcut^[i] x % 2 = 1) (hoj : shortcut^[j] x % 2 = 1)
    (hwi : 3*shortcut^[i] x+1 ∉ Set.range (fun t : ℕ => shortcut^[t] x))
    (hwj : 3*shortcut^[j] x+1 ∉ Set.range (fun t : ℕ => shortcut^[t] x))
    (ha : shortcut^[a] u = 3*shortcut^[i] x+1)
    (hb : shortcut^[b] v = 3*shortcut^[j] x+1)
    (he : shortcut^[k] u = shortcut^[k] v) (hl : min a k = min b k) : i = j := by
  by_cases ht : k ≤ a
  · have ha' : shortcut^[a-k] (shortcut^[k] u) = 3*shortcut^[i] x+1 := by
      rw [← iterate_add_apply, Nat.sub_add_cancel ht, ha]
    have hb' : shortcut^[b-k] (shortcut^[k] u) = 3*shortcut^[j] x+1 := by
      rw [he, ← iterate_add_apply, Nat.sub_add_cancel (by omega : k ≤ b), hb]
    have hab := le_antisymm (off_fork_label hoj hwi hb' ha') (off_fork_label hoi hwj ha' hb')
    rw [hab] at ha'
    have := ha'.symm.trans hb'
    exact h (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega))
      (show shortcut^[i] x = shortcut^[j] x by omega)
  have hab : a = b := by omega
  subst b
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ k by omega)
  have step (t : ℕ) (ho : shortcut^[t] x % 2 = 1) :
      shortcut (3*shortcut^[t] x+1) = shortcut (shortcut^[t] x) := by
    have aux (y : ℕ) (hy : y%2 = 1) : shortcut (3*y+1) = shortcut y := by
      unfold shortcut
      split <;> split <;> omega
    exact aux _ ho
  rw [hd, add_comm (a+1), iterate_add_apply shortcut d (a+1) u,
    iterate_add_apply shortcut d (a+1) v, iterate_succ_apply' shortcut a u,
    iterate_succ_apply' shortcut a v, ha, hb, step i hoi, step j hoj,
    ← iterate_succ_apply' shortcut i, ← iterate_succ_apply' shortcut j,
    ← iterate_add_apply, ← iterate_add_apply] at he
  have hh : d+(i+1) = d+(j+1) := h (Set.mem_Iio.mpr (by omega))
    (Set.mem_Iio.mpr (by omega)) he
  omega

end FormalDerivativeCollatz.Coupling
