import FormalDerivativeRiemann.DedekindBandPowerWindow
import FormalDerivativeElementary.PassageChain

/-! A power-sized family of windows at one scale. Every pair of windows works for all endpoint choices. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset

def bandRise (F : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∀ N : ℕ, ∃ n l r : ℕ,
    N ≤ n ∧ 2 ≤ n ∧ n ≤ 6*l ∧ l ≤ r ∧ r ≤ 2*n ∧ C * (n:ℝ)^(c-1) < F r - F l

theorem bandSurplus.rise {F : ℕ → ℝ} {c : ℝ} (h : bandSurplus F c) : bandRise F c := by
  intro C hC N
  obtain ⟨n,l,r,hN,hn,hl,hlr,hr,hs⟩ := h C hC N
  exact ⟨n,l,r,hN,hn,hl,by omega,by omega,
    hs l (mem_Icc.mpr ⟨le_rfl,by omega⟩) r (mem_Icc.mpr ⟨le_rfl,by omega⟩)⟩

def bandChain (F : ℕ → ℝ) (a b c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    ∃ x : Fin ⌊(n:ℝ)^(c-b)⌋₊ → ℕ,
      (∀ i, n ≤ 6*x i ∧ x i+⌊(n:ℝ)^a⌋₊ ≤ 2*n) ∧
      ∀ i j, i < j → x i+⌊(n:ℝ)^a⌋₊ < x j ∧
        ∀ u ∈ Icc (x i) (x i+⌊(n:ℝ)^a⌋₊), ∀ v ∈ Icc (x j) (x j+⌊(n:ℝ)^a⌋₊),
          ((j.val:ℝ)-i.val) * (n:ℝ)^(b-1) < F v - F u

theorem bandRise.chain {F : ℕ → ℝ} {d : ℕ} {a b c : ℝ}
    (h : bandRise F c) (hg : bandGrowth F d) (ha : 0 ≤ a) (hab : a < b) :
    bandChain F a b c := by
  intro N
  obtain ⟨M,hM⟩ := eventually_atTop.mp (bandGrowth_power hg ha hab)
  obtain ⟨n,l,r,hN,hn,hl,hlr,hr,hs⟩ := h 2 (by norm_num) (max N M)
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht : 2 * (⌊(n:ℝ)^(c-b)⌋₊:ℝ) * (n:ℝ)^(b-1) ≤ F r - F l := by
    refine le_trans ?_ hs.le
    rw [mul_assoc,← show c-b+(b-1) = c-1 by ring, Real.rpow_add hp]
    gcongr
    exact Nat.floor_le (by positivity)
  obtain ⟨x,hx,hsep⟩ := FormalDerivativeElementary.first_passage_chain
    (w := ⌊(n:ℝ)^a⌋₊) hlr (Real.rpow_pos_of_pos hp _) ht
      (fun i j hi hij hj hw => hM n (by omega) i j (by omega) hij (by omega) hw)
  exact ⟨n,by omega,hn,x,fun i => by have := hx i; constructor <;> omega,hsep⟩

end FormalDerivativeRiemann.Dedekind
