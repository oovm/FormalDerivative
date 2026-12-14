import FormalDerivativeCollatz.PrefixDensity

/-! Along a binary path that never settles, both opposite isolated
patterns recur outside a Lebesgue null set. No frequency bound is assumed. -/

namespace FormalDerivativeCollatz

open Set MeasureTheory Filter
set_option autoImplicit false
set_option maxHeartbeats 900000

def PrefixOscillates (P : ℕ → Prop) (x : ℝ) : Prop :=
  ¬ PrefixStable P x ∧ ¬ PrefixStable (fun n => ¬ P n) x

def RepeatedOpposite (P : ℕ → Prop) (x : ℝ) : Prop :=
  ∃ᶠ j in atTop, IsolatedOpposite P (dyadicPrefix x j)

variable {P : ℕ → Prop} {x : ℝ}

theorem OrbitInvariant.opposite (hP : OrbitInvariant P) :
    OrbitInvariant (fun n => ¬ P n) := fun n => not_congr (hP n)

theorem OrbitInvariant.odd_entries (hP : OrbitInvariant P) (hx : PrefixOscillates P x)
    (N : ℕ) : ∃ j ≥ N, Odd (dyadicPrefix x j) ∧ P (dyadicPrefix x j) := by
  classical
  by_contra! hn
  have hn₀ : ∃ i ≥ N, ¬ P (dyadicPrefix x i) := by
    by_contra! h
    exact hx.1 (eventually_atTop.2 ⟨N,h⟩)
  obtain ⟨i,hi,he⟩ := hn₀
  apply hx.2
  apply eventually_atTop.2
  refine ⟨i,fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact he
  | succ j hj ih =>
    by_cases ht : Odd (dyadicPrefix x (j+1))
    · exact hn _ (by omega) ht
    rw [Nat.odd_iff] at ht
    have hp := prefix_parent x j
    change ¬ P (dyadicPrefix x (j+1))
    rw [show dyadicPrefix x (j+1) = 2*dyadicPrefix x j by omega,hP.even_iff]
    exact ih

theorem OrbitInvariant.null_avoiding_tail (hP : OrbitInvariant P) (N : ℕ) :
    volume {x : ℝ | 0 < x ∧ PrefixOscillates P x ∧
      ∀ j ≥ N, ¬ IsolatedOpposite P (dyadicPrefix x j)} = 0 := by
  apply null_of_missing_prefix_cells
  intro x hx
  refine ⟨hx.1,fun B => ?_⟩
  obtain ⟨j,hj,ho,hn⟩ := hP.odd_entries hx.2.1 (N+B)
  have h₁ := prefix_parent x j
  have h₂ : dyadicPrefix x (j+2) / 2 = dyadicPrefix x (j+1) := prefix_parent x (j+1)
  refine ⟨j+2,by omega,4*dyadicPrefix x j,by omega,by omega,?_⟩
  intro y hy he
  exact hy.2.1.1 (hP.quarter_stable ho hn he fun i hi => hy.2.2 i (by omega))

theorem OrbitInvariant.ae_repeated (hP : OrbitInvariant P) :
    ∀ᵐ x : ℝ, 0 < x → PrefixOscillates P x → RepeatedOpposite P x := by
  have ht : ∀ᵐ x : ℝ, ∀ N : ℕ, ¬ (0 < x ∧ PrefixOscillates P x ∧
      ∀ j ≥ N, ¬ IsolatedOpposite P (dyadicPrefix x j)) := by
    apply ae_all_iff.mpr
    intro N
    rw [ae_iff]
    simpa only [not_not] using hP.null_avoiding_tail N
  filter_upwards [ht] with x hx hp ho
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  exact hx N ⟨hp,ho,hN⟩

theorem OrbitInvariant.ae_both_patterns (hP : OrbitInvariant P) :
    ∀ᵐ x : ℝ, 0 < x → PrefixOscillates P x →
      RepeatedOpposite P x ∧ RepeatedOpposite (fun n => ¬ P n) x := by
  classical
  filter_upwards [hP.ae_repeated,hP.opposite.ae_repeated] with x ha hb hp ho
  refine ⟨ha hp ho,hb hp ⟨ho.2,?_⟩⟩
  simpa only [PrefixStable,not_not] using ho.1

def PrefixNeighbors (P : ℕ → Prop) (x : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ k, k ≤ dyadicPrefix x j + 1 → dyadicPrefix x j ≤ k+1 → P k

theorem ae_prefix_neighbors (P : ℕ → Prop) :
    ∀ᵐ x : ℝ, 0 < x → PrefixStable P x → PrefixNeighbors P x := by
  classical
  have ht : ∀ᵐ x : ℝ, ∀ N : ℕ, ¬ (0 < x ∧ (∀ j ≥ N, P (dyadicPrefix x j)) ∧
      ¬ PrefixNeighbors P x) := by
    apply ae_all_iff.mpr
    intro N
    rw [ae_iff]
    simp only [not_not]
    apply null_of_missing_prefix_cells
    intro x hx
    refine ⟨hx.1,fun B => ?_⟩
    have h := hx.2.2
    rw [PrefixNeighbors,eventually_atTop] at h
    push Not at h
    obtain ⟨j,hj,k,hl,hu,hk⟩ := h (N+B)
    refine ⟨j,by omega,k,by omega,by omega,?_⟩
    intro y hy he
    exact hk (he ▸ hy.2.1 j (by omega))
  filter_upwards [ht] with x hx hp hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  exact by_contra fun h => hx N ⟨hp,hN,h⟩

end FormalDerivativeCollatz
