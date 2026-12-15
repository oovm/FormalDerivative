import FormalDerivativeCollatz.CoupledSlopeCutoff

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- An earlier repetition on either path would repeat its endpoint. -/
theorem FreshMeeting.simple {x t v s : ℕ} (h : FreshMeeting x t v s) :
    Set.InjOn (fun i => shortcut^[i] x) (Set.Iic t) ∧
    Set.InjOn (fun j => shortcut^[j] v) (Set.Iic s) := by
  have aux (y m : ℕ) (hu : ∀ i ≤ m, shortcut^[i] y = shortcut^[m] y → i = m) :
      Set.InjOn (fun i => shortcut^[i] y) (Set.Iic m) := by
    have step {i j : ℕ} (hle : i ≤ j) (hj : j ≤ m)
        (hij : shortcut^[i] y = shortcut^[j] y) : i = j := by
      have he : shortcut^[m-j+i] y = shortcut^[m] y := by
        rw [iterate_add_apply, hij, ← iterate_add_apply, Nat.sub_add_cancel hj]
      have := hu _ (by omega) he
      omega
    intro i hi j hj hij
    rcases le_total i j with h|h
    · exact step h hj hij
    exact (step h hi hij.symm).symm
  exact ⟨aux x t (fun i hi he => (h.2 i hi s le_rfl (h.1.trans he.symm)).1),
    aux v s (fun j hj he => (h.2 t le_rfl j hj (he.trans h.1)).2)⟩

theorem FreshMeeting.reverse_order {x t v s i j : ℕ}
    (h : FreshMeeting x t v s) (k : FreshMeeting x i v j) (ht : t < i) : j < s := by
  by_contra! hn
  exact ht.ne (k.2 t ht.le s hn h.1).1

/-- A third minimal meeting would let the two continuations from the
middle meeting repeat an earlier vertex on one of the outer paths. -/
theorem no_three_fresh {x v a b d i j k : ℕ} (ha : FreshMeeting x a v i)
    (hb : FreshMeeting x b v j) (hd : FreshMeeting x d v k)
    (hab : a < b) (hbd : b < d) : False := by
  have hji := ha.reverse_order hb hab
  have hkj := hb.reverse_order hd hbd
  rcases le_total (d-b) (i-j) with hl|hl
  · have he : shortcut^[d-b+j] v = shortcut^[k] v := by
      rw [iterate_add_apply, hb.1, ← iterate_add_apply, Nat.sub_add_cancel hbd.le, hd.1]
    have : d-b+j = k := ha.simple.2 (Set.mem_Iic.mpr (by omega))
      (Set.mem_Iic.mpr (by omega)) he
    omega
  · have he : shortcut^[i-j+b] x = shortcut^[a] x := by
      rw [iterate_add_apply, ← hb.1, ← iterate_add_apply, Nat.sub_add_cancel hji.le, ha.1]
    have : i-j+b = a := hd.simple.1 (Set.mem_Iic.mpr (by omega))
      (Set.mem_Iic.mpr (by omega)) he
    omega

end FormalDerivativeCollatz.Coupling
