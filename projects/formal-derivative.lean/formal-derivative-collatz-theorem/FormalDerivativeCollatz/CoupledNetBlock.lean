import FormalDerivativeCollatz.CoupledNetEscape

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

variable {x a : ℕ → ℕ} {b m l n q : ℕ}

theorem net_box_add (x : ℕ → ℕ) (b m l r s : ℕ) :
    netBox x b m l (r+s) = netBox x b m l r + netBox x b m (l+r) s := by
  unfold netBox
  rw [sum_range_add]
  simp only [add_assoc]

theorem net_box_block (hn : ∀ d ≥ l, 0 ≤ netLag x b m d)
    (hh : ∃ d ∈ Ico l (l+q), 1 ≤ netLag x b m d) : 1 ≤ netBox x b m l q := by
  obtain ⟨d,hd,hh⟩ := hh
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact hh.trans (single_le_sum (f := fun j => netLag x b m (l+j))
    (fun j _ => hn _ (by omega)) (mem_range.mpr (show t < q by omega)))

/-- Each translated full block contributes one unit, with no negative
    boundary term in the remaining incomplete block. -/
theorem net_box_pack (q : ℕ) (hn : ∀ d ≥ l, 0 ≤ netLag x b m d)
    (hh : ∀ u ≥ l, ∃ d ∈ Ico u (u+q), 1 ≤ netLag x b m d) (n : ℕ) :
    ((n/q:ℕ):ℤ) ≤ netBox x b m l n := by
  have hp (k : ℕ) : (k:ℤ) ≤ netBox x b m l (k*q) := by
    induction k with
    | zero => simp [netBox]
    | succ k ih =>
      rw [Nat.succ_mul,net_box_add,Nat.cast_succ]
      exact add_le_add ih (net_box_block (fun d hd => hn d (by omega))
        (hh _ (by omega)))
  have he : n/q*q+n%q = n := by rw [mul_comm,add_comm,Nat.mod_add_div]
  have hr : 0 ≤ netBox x b m (l+n/q*q) (n%q) :=
    sum_nonneg (fun _ _ => hn _ (by omega))
  have ht := add_le_add (hp (n/q)) hr
  rw [add_zero,← net_box_add,he] at ht
  exact ht

/-- A positive density bound on every translated late interval of lags.
    Its constants do not depend on the observation length or lag offset. -/
theorem net_escape_linear (h : ∀ t, 2^a t*x (t+1) = 3*x t+1)
    (ho : ∀ t, Odd (x t)) (hi : Injective x) (b : ℕ) :
    ∃ D q : ℕ, 0 < q ∧ ∀ l ≥ D, ∀ n m : ℕ, 0 < m →
      ((n/q:ℕ):ℤ) ≤ netBox x b m l n := by
  obtain ⟨D,q,_,hq,hn,hh⟩ := net_lag_blocks h ho hi b
  refine ⟨D,q,hq,?_⟩
  intro l hl n m hm
  apply net_box_pack q (fun d hd => hn d (hl.trans hd) m hm)
  intro u hu
  obtain ⟨d,hd,hw⟩ := hh u (hl.trans hu)
  exact ⟨d,hd,hw m hm⟩

end FormalDerivativeCollatz.Coupling
