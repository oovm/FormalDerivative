import FormalDerivativeCollatz.CoupledPrefixHeight

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- If an event at positive time t costs at most C times its distance
    from any earlier marked time, the total cost is at most C times the
    horizon. Zero is a free initial marker. -/
theorem prefix_chain_budget (w : ℕ → ℕ) (C : ℕ) (S : Finset ℕ) (N : ℕ)
    (hn : ∀ t ∈ S, t ≤ N) (hp : ∀ t ∈ S, 0 < t)
    (hw : ∀ t ∈ S, ∀ s < t, s = 0 ∨ s ∈ S → w t ≤ C*(t-s)) :
    ∑ t ∈ S, w t ≤ C*N := by
  induction S using Finset.induction_on_max generalizing N with
  | empty => simp
  | insert t S ht ih =>
    have hnot : t ∉ S := fun hh => (ht t hh).false
    have hle := hn t (mem_insert_self _ _)
    have hp' := hp t (mem_insert_self _ _)
    let m := S.sup id
    have hm : m < t := by
      have hsup : m ≤ t-1 := Finset.sup_le (fun r hr => Nat.le_sub_one_of_lt (ht r hr))
      omega
    have hm' : m = 0 ∨ m ∈ insert t S := by
      rcases S.eq_empty_or_nonempty with hs|hs
      · left
        simp [m,hs]
      right
      have hmax : m = S.max' hs := by
        apply le_antisymm
        · exact Finset.sup_le (fun r hr => le_max' _ _ hr)
        · exact le_sup (f := id) (max'_mem _ hs)
      rw [hmax]
      exact mem_insert_of_mem (max'_mem _ hs)
    have hb := ih m (fun r hr => le_sup (f := id) hr)
      (fun r hr => hp r (mem_insert_of_mem hr)) (by
        rintro r hr s hsr (hh|hh)
        · exact hw r (mem_insert_of_mem hr) s hsr (Or.inl hh)
        exact hw r (mem_insert_of_mem hr) s hsr (Or.inr (mem_insert_of_mem hh)))
    rw [sum_insert hnot]
    exact (add_le_add (hw t (mem_insert_self _ _) m hm hm') hb).trans
      (by rw [← Nat.mul_add,Nat.sub_add_cancel hm.le]; exact Nat.mul_le_mul_left _ hle)

/-- Different positive integer costs have at least triangular sum. -/
theorem prefix_chain_triangle (S : Finset ℕ) :
    S.card*(S.card+1) ≤ 2*∑ n ∈ S, (n+1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert t S ht ih =>
    have hnot : t ∉ S := fun hh => (ht t hh).false
    have hle : S.card ≤ t := (card_le_card (show S ⊆ range t from
      fun r hr => mem_range.mpr (ht r hr))).trans (card_range t).le
    rw [card_insert_of_notMem hnot,sum_insert hnot]
    nlinarith

end FormalDerivativeCollatz.Coupling
