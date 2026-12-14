import FormalDerivativeCollatz.RegisterTick
import FormalDerivativeCollatz.SlopeGlide

/-! A simple high prefix cannot spend the ratio required for a crossing.
The starting register is initialized afresh each time this is applied. -/

namespace FormalDerivativeCollatz

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem fr_valid_iterate {s : Register} (hs : 2*s.2 < s.1) (k : ℕ) :
    2*(frTick^[k] s).2 < (frTick^[k] s).1 := by
  induction k with
  | zero => exact hs
  | succ k ih => rw [iterate_succ_apply']; exact frTick_valid ih

theorem frRatio_prefix {s : Register} (hs : 2*s.2 < s.1) (k : ℕ) :
    frRatio s ≤ frRatio (frTick^[k] s) +
      ∑ j ∈ range k, (shortcut^[j] s.1 : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hl := (frRatio_tick (fr_valid_iterate hs k)).2.1
    rw [frTick_project] at hl
    rw [iterate_succ_apply',sum_range_succ]
    linarith

theorem frStart_valid {n : ℕ} (ho : Odd n) : 2*(frStart n).2 < (frStart n).1 := by
  have := Nat.odd_iff.mp ho
  simp only [frStart]
  omega

theorem fr_high_simple_prefix :
    ∃ B : ℕ, ∀ n : ℕ, Odd n → 5 ≤ n → ∀ k : ℕ,
      Set.InjOn (fun j => shortcut^[j] n) (Set.Iio k) →
      (∀ j < k, B ≤ shortcut^[j] n) → ¬ Crossed (frTick^[k] (frStart n)) := by
  obtain ⟨p,hp⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/47040)
    (by norm_num : (31:ℝ)/32 < 1)
  refine ⟨32^p,fun n ho hn k hi hh hc => ?_⟩
  have hm := prefix_reciprocal_tail hi (range k) (by exact Subset.rfl) p
    (fun j hj => hh j (mem_range.mp hj))
  have hv := frStart_valid ho
  have hstart : (2:ℝ)/5 ≤ frRatio (frStart n) := by
    have hodd := Nat.odd_iff.mp ho
    change (2:ℝ)/5 ≤ ((n/2 : ℕ) : ℝ)/n
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast (show 0 < n by omega))]
    exact_mod_cast (show 2*n ≤ n/2*5 by omega)
  have hend : frRatio (frTick^[k] (frStart n)) ≤ 1/3 := by
    let z := frTick^[k] (frStart n)
    have hv' : 2*z.2 < z.1 := fr_valid_iterate hv k
    change 3*z.2 ≤ z.1 at hc
    change (z.2 : ℝ)/z.1 ≤ 1/3
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < z.1 by omega)) (by norm_num)]
    exact_mod_cast (show z.2*3 ≤ 1*z.1 by omega)
  have ht := frRatio_prefix hv k
  rw [show (frStart n).1 = n from rfl] at ht
  linarith

theorem escape_without_register_crossing {x a : ℕ → ℕ}
    (h : ∀ i, 2^a i*x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i)) (hi : Injective x) :
    ∃ i : ℕ, 5 ≤ x i ∧ ∀ k : ℕ, ¬ Crossed (frTick^[k] (frStart (x i))) := by
  obtain ⟨B,hB⟩ := fr_high_simple_prefix
  have hin := odd_orbit_forces_injective h ho hi
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hin.nat_tendsto_atTop.eventually_ge_atTop (max B 5))
  let t := ∑ j ∈ range M, a j
  have hM' : M ≤ t := by
    calc
      M = ∑ _j ∈ range M, 1 := by simp
      _ ≤ t := sum_le_sum fun j _ => (shortcut_odd_run (ho j) (h j) (ho _)).1
  have he : shortcut^[t] (x 0) = x M := odd_clock_realization h ho M
  have hx := hM t hM'
  change max B 5 ≤ shortcut^[t] (x 0) at hx
  rw [he] at hx
  refine ⟨M,by omega,fun k => hB _ (ho M) (by omega) k ?_ ?_⟩
  · intro i _ j _ hij
    change shortcut^[i] (x M) = shortcut^[j] (x M) at hij
    rw [← he,← iterate_add_apply,← iterate_add_apply] at hij
    exact Nat.add_right_cancel (hin hij)
  · intro j _
    rw [← he,← iterate_add_apply]
    exact (le_max_left _ _).trans (hM (j+t) (by omega))

end FormalDerivativeCollatz
