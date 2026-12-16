import FormalDerivativeCollatz.CoupledDyadLayers

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- The initial and terminal terms in the signed inversion count.
    The image of the odd reference must be used in the second term. -/
def dyadPotential (v z : ℕ) : ℤ :=
  (dyadLayers v z : ℤ) + dyadLayers z (shortcut v)

def dyadPairScore (v z : ℕ) : ℤ :=
  if z%2 = 0 then
    (if z < v then 1 else 0) - (if shortcut v < shortcut z then 1 else 0)
  else 0

/-- The two mixed comparisons are exactly a difference along the
    halving branch. Shared images incur no strict output inversion. -/
theorem dyad_even_step {v z : ℕ} (hv : 0 < v) (hz : 0 < z) (he : z%2 = 0) :
    dyadPairScore v z = dyadPotential v (shortcut z) - dyadPotential v z := by
  have ht := twice_shortcut z
  rw [he,pow_zero,one_mul,add_zero] at ht
  have hl := dyad_layers_right (x := v) (shortcut_pos hz)
  have hr := dyad_layers_left (x := shortcut z) (shortcut_pos hv)
  rw [ht] at hl hr
  unfold dyadPairScore dyadPotential
  rw [ite_eq_left he]
  split_ifs at * <;> omega

/-- The correction from all ordered odd-odd pairs has one sign.
    The two mixed terms cancel by interchanging their indices. -/
theorem dyad_odd_square (s : Finset ℕ) (z : ℕ → ℕ) (ho : ∀ i ∈ s, z i % 2 = 1) :
    (∑ i ∈ s, ∑ j ∈ s,
      (dyadPotential (z i) (z j) - dyadPotential (z i) (shortcut (z j)))) =
      ∑ i ∈ s, ∑ j ∈ s, (dyadLoss (z i) (z j) : ℤ) := by
  have aux (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) :
      dyadPotential (z i) (z j) - dyadPotential (z i) (shortcut (z j)) =
        (dyadLoss (z i) (z j) : ℤ) +
        ((dyadLayers (z j) (shortcut (z i)) : ℤ) - dyadLayers (z i) (shortcut (z j))) +
        ((dyadLayers (shortcut (z i)) (shortcut (z j)) : ℤ) -
          dyadLayers (shortcut (z j)) (shortcut (z i))) := by
    have := dyad_odd_split (ho i hi) (ho j hj)
    unfold dyadPotential
    omega
  have hs (f : ℕ → ℕ → ℤ) :
      (∑ i ∈ s, ∑ j ∈ s, (f i j - f j i)) = 0 := by
    simp only [sum_sub_distrib]
    exact sub_eq_zero.mpr (sum_comm)
  have he := hs (fun i j => (dyadLayers (z j) (shortcut (z i)) : ℤ))
  have hf := hs (fun i j => (dyadLayers (shortcut (z i)) (shortcut (z j)) : ℤ))
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, ((dyadLoss (z i) (z j) : ℤ) +
        ((dyadLayers (z j) (shortcut (z i)) : ℤ) - dyadLayers (z i) (shortcut (z j))) +
        ((dyadLayers (shortcut (z i)) (shortcut (z j)) : ℤ) -
          dyadLayers (shortcut (z j)) (shortcut (z i)))) := by
      exact sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => aux i j hi hj))
    _ = _ := by simp only [sum_add_distrib,he,hf,add_zero]

def dyadOddTimes (z : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => z i % 2 = 1

/-- Exact boundary formula on a prefix, with multiplicity, including
    paths that enter a cycle or have already made several laps. -/
theorem dyad_boundary {z : ℕ → ℕ} (hp : ∀ i, 0 < z i)
    (ht : ∀ i, z (i+1) = shortcut (z i)) (n : ℕ) :
    (∑ i ∈ dyadOddTimes z n, ∑ j ∈ range n, dyadPairScore (z i) (z j)) =
      (∑ i ∈ dyadOddTimes z n, (dyadPotential (z i) (z n) - dyadPotential (z i) (z 0))) +
      ∑ i ∈ dyadOddTimes z n, ∑ j ∈ dyadOddTimes z n, (dyadLoss (z i) (z j) : ℤ) := by
  have ho (i : ℕ) (hi : i ∈ dyadOddTimes z n) : z i % 2 = 1 := (mem_filter.mp hi).2
  rw [← dyad_odd_square _ _ ho, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  let f (j : ℕ) := dyadPotential (z i) (z j)
  have ha (j : ℕ) : dyadPairScore (z i) (z j) =
      (f (j+1)-f j) + (if z j % 2 = 1 then
        dyadPotential (z i) (z j) - dyadPotential (z i) (shortcut (z j)) else 0) := by
    dsimp only [f]
    rw [ht]
    rcases Nat.mod_two_eq_zero_or_one (z j) with h|h
    · rw [dyad_even_step (hp i) (hp j) h,ite_eq_right (by omega),add_zero]
    · simp [dyadPairScore,h]
  simp_rw [ha]
  rw [sum_add_distrib, sum_range_sub, ← sum_filter]
  rfl

end FormalDerivativeCollatz.Coupling
