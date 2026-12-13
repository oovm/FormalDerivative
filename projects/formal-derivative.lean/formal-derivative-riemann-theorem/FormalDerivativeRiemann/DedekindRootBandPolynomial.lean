import FormalDerivativeRiemann.DedekindRootChoice
import FormalDerivativeRiemann.DedekindPolynomialWindow

/-! Beyond the index of the primitive integer, all window differences are read on one integer polynomial. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

variable {K : Type*} [Field K] [NumberField K]

noncomputable def polynomialRootBand (θ : 𝓞 K) (k n : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE n,
    ((if residueRootCount (minpoly ℤ θ) p = k then 1 else 0 : ℕ):ℝ) *
      Real.log p * ((p:ℝ)-1)/(p:ℝ)^2) -
    galoisRootShare (minpoly ℚ (θ:K)) k * Real.log n

theorem polynomialRootBand_diff (θ : 𝓞 K) (he : 0 < θ.exponent) (k : ℕ)
    {u v : ℕ} (hu : θ.exponent ≤ u) (huv : u ≤ v) :
    polynomialRootBand θ k v - polynomialRootBand θ k u =
      rootBand K (minpoly ℚ (θ:K)) k v - rootBand K (minpoly ℚ (θ:K)) k u := by
  have hsub : Nat.primesLE u ⊆ Nat.primesLE v := by
    intro p h
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨hl.trans huv,hp⟩
  unfold polynomialRootBand rootBand
  rw [sub_sub_sub_comm,← sum_sdiff_eq_sub hsub]
  conv_rhs => rw [sub_sub_sub_comm,← sum_sdiff_eq_sub hsub]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hp' := (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).2
  have hnd : ¬ p ∣ θ.exponent := fun h =>
    (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd he h).trans hu,hp'⟩)
  rw [linearMultiplicity_eq_root_count θ hp' hnd]

theorem bandChain.of_tail {F G : ℕ → ℝ} {a b c : ℝ} {M : ℕ}
    (h : bandChain F a b c)
    (he : ∀ u v : ℕ, M ≤ u → u ≤ v → G v - G u = F v - F u) :
    bandChain G a b c := by
  intro N
  obtain ⟨n,hn,h₂,x,hx,hsep⟩ := h (max N (6*M))
  refine ⟨n,by omega,h₂,x,hx,?_⟩
  intro i j hij
  obtain ⟨hgap,hh⟩ := hsep i j hij
  refine ⟨hgap,fun u hu v hv => ?_⟩
  have hl := (hx i).1
  have hu' := mem_Icc.mp hu
  have hv' := mem_Icc.mp hv
  rw [he u v (by omega) (by omega)]
  exact hh u hu v hv

end FormalDerivativeRiemann.Dedekind
