import FormalDerivativeRiemann.DedekindFrobCoreLower

/-! Pair consecutive levels without reuse. Each fixed intersection pays for the original interval, even under independent dilations. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

def disjointCores (L : Type*) [Field L] [NumberField L] (g : L ≃ₐ[ℚ] L) (a b c : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    ∃ x y : Fin (⌊(n:ℝ)^(c-b)⌋₊ / 2) → ℕ,
      (∀ i, n ≤ 6*x i ∧ x i + ⌊(n:ℝ)^a⌋₊ < y i ∧ y i ≤ 2*n ∧
        (Real.log (y i) - Real.log (x i)) / Module.finrank ℚ L +
          (n:ℝ)^(b-1)/2 < coreMass L g n a (x i) (y i)) ∧
      ∀ i j, i < j → ∀ s t : ℝ, 1 ≤ s → s ≤ 1 + (n:ℝ)^(a-1)/2 → 1 ≤ t →
        Disjoint (stretchedPrimes s (x i) (y i)) (stretchedPrimes t (x j) (y j))

theorem disjointCores_of_bandChain (g : K ≃ₐ[ℚ] K) {a b c : ℝ} (hab : a ≤ b)
    (h : bandChain (placeBand K g) a b c) : disjointCores K g a b c := by
  intro N
  obtain ⟨n,hn,h₂,z,hz,hs⟩ := h N
  let m := ⌊(n:ℝ)^(c-b)⌋₊
  let l : Fin (m/2) → Fin m := fun i => ⟨2*i.val,by omega⟩
  let r : Fin (m/2) → Fin m := fun i => ⟨2*i.val+1,by omega⟩
  have hu (k : Fin m) : z k ≤ 2*n := by have := (hz k).2; omega
  refine ⟨n,hn,h₂,fun i => z (l i),fun i => z (r i),?_,?_⟩
  · intro i
    obtain ⟨hgap,hh⟩ := hs (l i) (r i) (by simp [l,r,Fin.lt_def])
    refine ⟨(hz (l i)).1,hgap,hu _,?_⟩
    have he := coreMass_lower g h₂ (hz (l i)).1 (hu _) hgap hab (D := 1) le_rfl
      (fun u hmem => by
        have hpair := hh u hmem (z (r i)) (mem_Icc.mpr ⟨le_rfl,Nat.le_add_right _ _⟩)
        simpa [l,r] using hpair)
    simpa only [one_mul] using he
  · intro i j hij s t hs₁ hs₂ ht
    have hij' : r i < l j := by
      change 2*i.val+1 < 2*j.val
      omega
    exact stretchedPrimes_disjoint (by omega) (hu (r i)) (hs _ _ hij').1 hs₁ hs₂ ht

theorem disjointCores_of_zero (θ : 𝓞 K) (he : 0 < θ.exponent)
    (hd : (minpoly ℚ (θ:K)).natDegree = Module.finrank ℚ K)
    {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlo : 1/2 < ρ.re) (hlt : ρ.re < 1) :
    ∃ g : (minpoly ℚ (θ:K)).Gal, ∀ a b c : ℝ, 1/2 < a → a < b → b < c → c < ρ.re →
      disjointCores (minpoly ℚ (θ:K)).SplittingField g a b c := by
  obtain ⟨g,_,h⟩ := placeBand_of_zero θ he hd hz hlo hlt
  exact ⟨g,fun a b c ha hab hbc hc =>
    disjointCores_of_bandChain g hab.le (h a b c ha hab hbc hc)⟩

end FormalDerivativeRiemann.Dedekind
