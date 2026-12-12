import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A common direction forced by two first derivatives

At a fixed point, c contains the already weighted monomial values and
b the weighted derivatives of the polynomial coefficients. The two
directional observations differ only in the logarithmic velocities.
-/

namespace FormalDerivativeSchanuel.JetBalance

variable {K ι : Type*} [Field K] {s : Finset ι} {x y b c : ι → K}
    {u v r t : K}

def moment (s : Finset ι) (x c : ι → K) : K := ∑ i ∈ s, x i * c i

def along (s : Finset ι) (x y b c : ι → K) (u v : K) : K :=
  ∑ i ∈ s, (b i + (u * x i + v * y i) * c i)

/-- Subtract the first derivatives, retaining their common point and weights. -/
theorem balance (h₁ : along s x y b c u v = 0) (h₂ : along s x y b c r t = 0) :
    (u - r) * moment s x c + (v - t) * moment s y c = 0 := by
  suffices he : (u - r) * moment s x c + (v - t) * moment s y c =
      along s x y b c u v - along s x y b c r t by rw [he, h₁, h₂, sub_zero]
  unfold along moment
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- No two gradients can be transverse when a common nonzero direction
annihilates both. -/
theorem minor {X Y X' Y' : K}
    (hne : u ≠ 0 ∨ v ≠ 0)
    (h : u * X + v * Y = 0) (h' : u * X' + v * Y' = 0) :
    X * Y' - X' * Y = 0 := by
  rcases hne with hu | hv
  · apply mul_left_cancel₀ hu
    linear_combination Y' * h - Y * h'
  · apply mul_left_cancel₀ hv
    linear_combination X * h' - X' * h

/-- If the velocities separate the monomials, simultaneous vanishing
of the value and the directional moment excludes two surviving terms. -/
theorem two_terms {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (hs : ∀ k ∈ s, k ≠ i → k ≠ j → c k = 0)
    (h0 : ∑ k ∈ s, c k = 0)
    (h1 : u * moment s x c + v * moment s y c = 0)
    (hsep : u * (x i - x j) + v * (y i - y j) ≠ 0) :
    c i = 0 ∧ c j = 0 := by
  classical
  have e (f : ι → K) (hf : ∀ k, c k = 0 → f k = 0) :
      ∑ k ∈ s, f k = f i + f j := by
    rw [← Finset.add_sum_erase _ f hi]
    have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    rw [Finset.sum_eq_single_of_mem j hj']
    intro k hk hkj
    obtain ⟨hki, hks⟩ := Finset.mem_erase.mp hk
    exact hf k (hs k hks hki hkj)
  rw [e c (fun _ h => h)] at h0
  unfold moment at h1
  rw [e _ (fun k hk => by rw [hk, mul_zero]), e _ (fun k hk => by rw [hk, mul_zero])] at h1
  have hci : c i = 0 := by
    apply mul_left_cancel₀ hsep
    linear_combination h1 - (u * x j + v * y j) * h0
  exact ⟨hci, by simpa [hci] using h0⟩

end FormalDerivativeSchanuel.JetBalance
