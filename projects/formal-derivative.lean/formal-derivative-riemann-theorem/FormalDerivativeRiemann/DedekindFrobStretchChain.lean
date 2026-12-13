import FormalDerivativeRiemann.DedekindFrobStretchLower

/-! All pairs in a single chain retain their excess throughout one common interval of real dilations. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

def stretchChain (L : Type*) [Field L] [NumberField L] (g : L ≃ₐ[ℚ] L) (a b c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 144 ≤ n ∧
    ∃ x : Fin ⌊(n:ℝ)^(c-b)⌋₊ → ℕ,
      (∀ i, n ≤ 6*x i ∧ x i + ⌊(n:ℝ)^a⌋₊ ≤ 2*n) ∧
      ∀ i j, i < j → x i + ⌊(n:ℝ)^a⌋₊ < x j ∧
        ∀ t : ℝ, 1 ≤ t → t ≤ 1 + (n:ℝ)^(a-1)/2 →
          (Real.log (x j) - Real.log (x i)) / Module.finrank ℚ L +
            ((j.val:ℝ)-i.val) * (n:ℝ)^(b-1)/2 < stretchedMass L g t (x i) (x j)

theorem stretchChain_of_bandChain (g : K ≃ₐ[ℚ] K) {a b c : ℝ} (hb : 1/2 ≤ b)
    (h : bandChain (placeBand K g) a b c) : stretchChain K g a b c := by
  intro N
  obtain ⟨n,hn,h₂,x,hx,hs⟩ := h (max N 144)
  refine ⟨n,by omega,by omega,x,hx,?_⟩
  intro i j hij
  obtain ⟨hgap,hpair⟩ := hs i j hij
  refine ⟨hgap,fun t ht ht' => ?_⟩
  have hm (k : Fin ⌊(n:ℝ)^(c-b)⌋₊) := floor_stretch_mem (x := x k) (a := a)
    (show 0 < n by omega) (show x k ≤ 2*n by have := (hx k).2; omega) ht ht'
  have hd : (1:ℝ) ≤ (j.val:ℝ)-i.val := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1 + i.val ≤ j.val by omega)
  exact stretchedMass_lower g (by omega) (hx i).1 (hx j).1 (by omega) ht hb hd
    (hpair _ (hm i) _ (hm j))

theorem stretchChain_of_zero (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ g : (minpoly ℚ (θ:K)).Gal, ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
      stretchChain (minpoly ℚ (θ:K)).SplittingField g a b c := by
  obtain ⟨g,_,h⟩ := placeBand_of_zero θ he hd hz hlo hlt
  exact ⟨g,fun a b c ha hab hbc hc =>
    stretchChain_of_bandChain g (ha.trans hab).le (h a b c ha hab hbc hc)⟩

end FormalDerivativeRiemann.Dedekind
