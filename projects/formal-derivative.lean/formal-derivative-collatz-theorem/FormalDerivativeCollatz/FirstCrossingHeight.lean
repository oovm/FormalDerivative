import FormalDerivativeCollatz.RegisterEscape

/-! A first crossing above a fixed height must itself be periodic.
At a low visit we retain both registers, including their history. -/

namespace FormalDerivativeCollatz

open Function Finset
set_option autoImplicit false
set_option maxHeartbeats 800000

def FirstCross (s : Register) (d : ℕ) : Prop :=
  Crossed (frStep^[d] s) ∧ ∀ j < d, ¬ Crossed (frStep^[j] s)

theorem FirstCross.shift {s : Register} {d j : ℕ} (hf : FirstCross s d) (hj : j ≤ d) :
    FirstCross (frStep^[j] s) (d-j) := by
  constructor
  · rw [← iterate_add_apply,Nat.sub_add_cancel hj]
    exact hf.1
  · intro i hi
    rw [← iterate_add_apply]
    exact hf.2 _ (by omega)

theorem bounded_start_first_cross (B : ℕ) :
    ∃ C : ℕ, ∀ s : Register, s.1 < B → s.2 < B → ∀ d : ℕ, FirstCross s d →
      (frStep^[d] s).1 ≤ C := by
  classical
  have h (s : Register) : ∃ c : ℕ, ∀ d, FirstCross s d → (frStep^[d] s).1 ≤ c := by
    by_cases hex : ∃ j, FirstCross s j
    · obtain ⟨j,hj⟩ := hex
      refine ⟨(frStep^[j] s).1,fun d hd => ?_⟩
      rcases lt_trichotomy d j with h|h|h
      · exact (hj.2 d h hd.1).elim
      · rw [h]
      · exact (hd.2 j h hj.1).elim
    push Not at hex
    exact ⟨0,fun d hd => (hex d hd).elim⟩
  choose c hc using h
  refine ⟨((range B) ×ˢ (range B)).sup c,fun s hx hq d hd => ?_⟩
  exact (hc _ _ hd).trans (le_sup (f := c) (mem_product.mpr ⟨mem_range.mpr hx,mem_range.mpr hq⟩))

theorem repeated_prefix_returns {n k : ℕ}
    (hi : ¬ Set.InjOn (fun j => shortcut^[j] n) (Set.Iio k)) :
    Returns (shortcut^[k] n) := by
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨i,hi,j,hj,he,hne⟩ := hi
  change shortcut^[i] n = shortcut^[j] n at he
  have aux (a b : ℕ) (hab : a < b) (hb : b < k)
      (heq : shortcut^[a] n = shortcut^[b] n) : Returns (shortcut^[k] n) := by
    have hp : IsPeriodicPt shortcut (b-a) (shortcut^[a] n) := by
      change shortcut^[b-a] (shortcut^[a] n) = shortcut^[a] n
      rw [← iterate_add_apply,Nat.sub_add_cancel hab.le,heq]
    have hr := hp.apply_iterate (k-a)
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega : a ≤ k)] at hr
    exact ⟨b-a,by omega,hr⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux i j h hj he
  · exact aux j i h hi he.symm

theorem first_cross_bounded_or_periodic :
    ∃ C : ℕ, ∀ n : ℕ, Odd n → 5 ≤ n → ∀ d : ℕ, FirstCross (frStart n) d →
      (frStep^[d] (frStart n)).1 ≤ C ∨ Returns (frStep^[d] (frStart n)).1 := by
  obtain ⟨B,hB⟩ := fr_high_simple_prefix
  obtain ⟨C,hC⟩ := bounded_start_first_cross B
  refine ⟨C,fun n ho hn d hd => ?_⟩
  obtain ⟨k,hk⟩ := frStep_crossing_tick d hd.1 hd.2
  have he : frStep^[d] (frStart n) = frTick^[k] (frStart n) := by rw [hk,frTick_clock]
  have hep : (frStep^[d] (frStart n)).1 = shortcut^[k] n := by rw [he,frTick_project]; rfl
  by_cases hi : Set.InjOn (fun j => shortcut^[j] n) (Set.Iio k)
  · have hl : ¬ ∀ j < k, B ≤ shortcut^[j] n := by
      intro hall
      exact hB _ ho hn k hi hall (he ▸ hd.1)
    push Not at hl
    obtain ⟨j,hj,hx⟩ := hl
    let l := j + oddSteps j (frStart n).1
    have hm : Monotone (fun t => oddSteps t (frStart n).1) :=
      monotone_nat_of_le_succ (fun t => by rw [oddSteps_succ]; omega)
    have ht : l ≤ d := by rw [hk]; exact Nat.add_le_add hj.le (hm hj.le)
    have hx' : (frTick^[j] (frStart n)).1 < B := by rw [frTick_project]; exact hx
    have hv := fr_valid_iterate (frStart_valid ho) j
    have hs := hd.shift ht
    have hh := hC (frStep^[l] (frStart n)) (by unfold l; rw [frTick_clock]; exact hx')
      (by unfold l; rw [frTick_clock]; omega) _ hs
    rw [← iterate_add_apply,Nat.sub_add_cancel ht] at hh
    exact Or.inl hh
  · exact Or.inr (hep.symm ▸ repeated_prefix_returns hi)

end FormalDerivativeCollatz
