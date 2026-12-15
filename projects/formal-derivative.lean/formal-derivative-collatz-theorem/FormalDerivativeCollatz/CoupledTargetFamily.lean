import FormalDerivativeCollatz.CoupledTargetOrigin

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real
open scoped Classical

noncomputable def meshOrder (X : ℕ) :=
  Nat.findGreatest RotationDenominator (gridOrder X).sqrt

theorem meshOrder_tendsto : Tendsto meshOrder atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨k,hk,ha⟩ := rotation_denominators_unbounded B
  filter_upwards [gridOrder_eventually (k*k)] with X hx
  exact hk.le.trans (Nat.le_findGreatest (Nat.le_sqrt.mpr hx) ha)

theorem meshOrder_spec {X : ℕ} (hk : 5 ≤ meshOrder X) :
    RotationDenominator (meshOrder X) ∧ meshOrder X ≤ (gridOrder X).sqrt := by
  unfold meshOrder at *
  exact ⟨Nat.findGreatest_of_ne_zero rfl (by omega),Nat.findGreatest_le _⟩

theorem TargetCut.separate {n R d i j l m x y : ℕ} {w : ℝ} {u : ℕ → ℕ}
    (hr : 1 ≤ R) (hn : 32^(512*R) ≤ n) (hd : d ≤ R)
    (ha : TargetCut n R d i (u i) w) (hb : TargetCut n R d j (u j) w)
    (hx : x = u i ∨ x = u i+1) (hy : y = u j ∨ y = u j+1)
    (hl : GridWindow R x l) (hm : GridWindow R y m) (ht : l-m+(m-l) < d)
    (he : shortcut^[l] x = shortcut^[m] y) : i = j ∧ x = y ∧ l = m := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact (ha.excludes hb hr hn hd h hx hy hl hm ht he).elim
  · exact ⟨rfl,ha.same hr hn hd hx hy hl hm ht he⟩
  · exact (hb.excludes ha hr hn hd h hy hx hm hl (by omega) he.symm).elim

/-- Every finite list is prescribed before the cuts are chosen.
    Repeated target positions are allowed, and the observation times come last. -/
theorem failure_prescribed_targets (hf : ¬IntegerCollatz) :
    ∀ᶠ X : ℕ in atTop, let R := gridOrder X; let d := R.sqrt
      ∀ Y : ℕ → ℝ, (∀ i < d/8, (X:ℝ) ≤ Y i ∧ Y i ≤ 2*X) →
      ∃ u : ℕ → ℕ,
        (∀ i < d/8, Y i < u i ∧ (u i+1:ℕ) < Y i * exp (6/meshOrder X) ∧
          ¬HitsOne (u i) ∧ HitsOne (u i+1) ∧
          ∀ x, x = u i ∨ x = u i+1 → ∀ t ≤ 7*R, GridWindow R x t) ∧
        (∀ i < d/8, ∀ j < d/8, ∀ x y l m : ℕ,
          (x = u i ∨ x = u i+1) → (y = u j ∨ y = u j+1) →
          GridWindow R x l → GridWindow R y m → l-m+(m-l) < d →
          shortcut^[l] x = shortcut^[m] y → i = j ∧ x = y ∧ l = m) := by
  filter_upwards [failure_target_source hf, failure_grids hf,
    tendsto_atTop.mp meshOrder_tendsto 5, eventually_ge_atTop 1] with X hs hg hk hp
  obtain ⟨n,hs⟩ := hs
  obtain ⟨_,_,hg⟩ := hg
  obtain ⟨hm,hkd⟩ := meshOrder_spec hk
  intro R d Y hY
  have hc (i : ℕ) (hi : i < d/8) := hs.place hp hm hk hkd hi (hY i hi).1 (hY i hi).2
  choose! u hu hu' using hc
  refine ⟨u,?_,?_⟩
  · intro i hi
    have hy : 0 < Y i := lt_of_lt_of_le (by exact_mod_cast hp : (0:ℝ) < X) (hY i hi).1
    have h₁ := (hu i hi).colors
    obtain ⟨h₂,h₃⟩ := hu' i hi
    have hp' : 0 < u i := by
      obtain ⟨_,_,_,_,_,_,_,h⟩ := hu i hi
      exact (h.tag (lt_of_lt_of_le (by positivity) hs.size) (Or.inl rfl)).1
    have hy' := (log_lt_log_iff hy (by positivity)).mp h₂
    have hX : X < u i := by exact_mod_cast (hY i hi).1.trans_lt hy'
    refine ⟨hy',?_,h₁.1,h₁.2,fun x hx t ht => hg.initial (by omega) ht⟩
    rw [← log_lt_log_iff (by positivity) (by positivity),log_mul hy.ne' (by positivity),log_exp]
    exact h₃
  · intro i hi j hj x y l m hx hy hl hm' ht he
    exact TargetCut.separate (by have := hs.scale; omega) hs.size (Nat.sqrt_le_self _)
      (hu i hi) (hu j hj) hx hy hl hm' ht he

end FormalDerivativeCollatz.Coupling
