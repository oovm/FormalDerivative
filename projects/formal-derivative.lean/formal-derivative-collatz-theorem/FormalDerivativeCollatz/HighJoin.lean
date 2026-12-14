import FormalDerivativeCollatz.OutsideLag

/-! Trim the smaller trajectory at its last visit below the threshold.
The two high prefixes can be arbitrarily long. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 800000

structure HighJoin (n v d j : ℕ) : Prop where
  pos : 0 < v
  lt : v < n
  nonempty : 0 < j
  left : ∀ t ≤ j+d, n ≤ shortcut^[t] n
  right : ∀ t, 0 < t → t ≤ j → n ≤ shortcut^[t] v
  meet : shortcut^[j+d] n = shortcut^[j] v
  simpleLeft : Set.InjOn (fun t => shortcut^[t] n) (Set.Iio (j+d))
  simpleRight : Set.InjOn (fun t => shortcut^[t] v) (Set.Iio j)

theorem HighJoin.entrance {n v d j : ℕ} (h : HighJoin n v d j) :
    v%2 = 1 ∧ 2*n ≤ 3*v+1 := by
  have ht := h.right 1 (by decide) h.nonempty
  rw [iterate_one,shortcut] at ht
  have := h.lt
  split at ht <;> omega

private theorem simple_above {x n L : ℕ}
    (hh : ∀ t, 0 < t → t ≤ L → n ≤ shortcut^[t] x)
    (hend : ∃ K, ∀ t ≥ K, shortcut^[t] x < n) :
    Set.InjOn (fun t => shortcut^[t] x) (Set.Iio L) := by
  obtain ⟨K,hK⟩ := hend
  have aux (a b : ℕ) (hab : a < b) (hb : b < L)
      (he : shortcut^[a] x = shortcut^[b] x) : False := by
    have hr (s : ℕ) : shortcut^[s*(b-a)+b] x = shortcut^[b] x := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Nat.succ_mul,add_comm (s*(b-a)),add_assoc,iterate_add_apply,ih,
          ← he,← iterate_add_apply,Nat.sub_add_cancel hab.le,he]
    have hle : K ≤ K*(b-a)+b :=
      (Nat.le_mul_of_pos_right K (by omega : 0 < b-a)).trans (Nat.le_add_right _ _)
    have hl := hK _ hle
    rw [hr] at hl
    exact hl.not_ge (hh b (by omega) hb.le)
  intro a ha b hb he
  exact le_antisymm (le_of_not_gt fun h => aux b a h ha he.symm)
    (le_of_not_gt fun h => aux a b h hb he)

/-- Every pre-descent intersection of a record with a smaller history
has a representative starting at the last low point of that history. -/
theorem record_high_join {k i : ℕ} (hf : ∀ t ≤ i, firstOutside k ≤ shortcut^[t] (firstOutside k))
    (hm : ∃ j v : ℕ, 0 < v ∧ v < firstOutside k ∧
      shortcut^[i] (firstOutside k) = shortcut^[j] v) :
    ∃ v d j, HighJoin (firstOutside k) v d j ∧ i = j+d ∧ 0 < d ∧ j < k ∧
      firstOutside k < firstOutside (k+d) := by
  classical
  let j := Nat.find hm
  obtain ⟨v,hv,hl,he⟩ := Nat.find_spec hm
  change shortcut^[i] (firstOutside k) = shortcut^[j] v at he
  have hp := firstOutside_gt_two k
  have hj : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega,iterate_zero_apply] at he
    have := hf i le_rfl
    omega
  have hr (t : ℕ) (ht : 0 < t) (htj : t ≤ j) : firstOutside k ≤ shortcut^[t] v := by
    by_contra! hu
    apply Nat.find_min hm (show j-t < Nat.find hm from Nat.sub_lt hj ht)
    exact ⟨_,shortcut_pos_iterate hv t,hu,by rw [← iterate_add_apply,Nat.sub_add_cancel htj,he]⟩
  have hend (t : ℕ) (h : k ≤ t) : shortcut^[t] v < firstOutside k :=
    (below_firstOutside hv (hl.trans_le (firstOutside_mono h))).trans_lt hp
  have hjk : j < k := lt_of_not_ge fun h => (hend j h).not_ge (hr j hj le_rfl)
  have hji : j < i := by
    by_contra! hu
    exact hl.not_ge (plateau_excludes_smaller (k := k) (r := 0) rfl hu hjk.le hv he)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hji.le
  have he' : shortcut^[j+d] (firstOutside k) = shortcut^[j] v := by rw [← hd]; exact he
  have hleft (t : ℕ) (ht : j+d+k ≤ t) :
      shortcut^[t] (firstOutside k) < firstOutside k := by
    rw [← Nat.sub_add_cancel (show j+d ≤ t by omega),iterate_add_apply,he',← iterate_add_apply]
    exact hend _ (by omega)
  refine ⟨v,d,j,⟨hv,hl,hj,fun t ht => hf t (by omega),hr,he',?_,?_⟩,hd,by omega,hjk,
    (outside_lag_iff k d).mpr ⟨v,j,hv,hl,hjk.le,he'⟩⟩
  · exact simple_above (fun t _ ht => hf t (by omega)) ⟨_,hleft⟩
  · exact simple_above hr ⟨k,hend⟩

end FormalDerivativeCollatz
