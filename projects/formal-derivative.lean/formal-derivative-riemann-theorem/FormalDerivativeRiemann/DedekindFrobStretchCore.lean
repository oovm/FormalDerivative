import FormalDerivativeRiemann.DedekindFrobStretchChain

/-! The primes surviving every dilation form a single half-open core. Distinct separated windows do not share primes even under independent dilations. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Finset Polynomial FormalDerivativeElementary

open scoped Classical
attribute [local instance] FormalDerivativeElementary.complexSplitLift
  FormalDerivativeElementary.splittingLiftField

variable {K : Type*} [Field K] [NumberField K]

theorem stretchedPrimes_disjoint {n x y z w : ℕ} {a s t : ℝ}
    (hn : 0 < n) (hy : y ≤ 2*n) (hgap : y + ⌊(n:ℝ)^a⌋₊ < z)
    (hs : 1 ≤ s) (hs' : s ≤ 1 + (n:ℝ)^(a-1)/2) (ht : 1 ≤ t) :
    Disjoint (stretchedPrimes s x y) (stretchedPrimes t z w) := by
  have h₁ := (mem_Icc.mp (floor_stretch_mem hn hy hs hs')).2
  have h₂ : z ≤ ⌊t*z⌋₊ := Nat.le_floor (le_mul_of_one_le_left (Nat.cast_nonneg _) ht)
  refine Finset.disjoint_left.mpr fun p hp hq => ?_
  have hr := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primesLE.mpr
    ⟨hr.1.trans (h₁.trans (hgap.le.trans h₂)),hr.2⟩)

noncomputable def stretchCore (n : ℕ) (a : ℝ) (x y : ℕ) : Finset ℕ :=
  stretchedPrimes 1 ⌊(1 + (n:ℝ)^(a-1)/2)*x⌋₊ y

theorem stretchCore_mem {n x y p : ℕ} {a : ℝ} :
    p ∈ stretchCore n a x y ↔ p.Prime ∧ (1 + (n:ℝ)^(a-1)/2)*x < p ∧ p ≤ y := by
  rw [stretchCore,mem_stretchedPrimes (by norm_num : (0:ℝ) ≤ 1),one_mul,one_mul,
    Nat.cast_le,Nat.cast_lt]
  rw [Nat.floor_lt (by positivity)]

theorem stretchCore_iff {n x y p : ℕ} {a : ℝ} :
    p ∈ stretchCore n a x y ↔
      ∀ t : ℝ, 1 ≤ t → t ≤ 1 + (n:ℝ)^(a-1)/2 → p ∈ stretchedPrimes t x y := by
  rw [stretchCore_mem]
  have hT : 1 ≤ 1 + (n:ℝ)^(a-1)/2 := le_add_of_nonneg_right (by positivity)
  constructor
  · rintro ⟨hp,hx,hy⟩ t ht ht'
    exact (mem_stretchedPrimes (by linarith : 0 ≤ t)).mpr ⟨hp,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg _)) hx,
      (Nat.cast_le.mpr hy).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ht)⟩
  · intro h
    have h₁ := (mem_stretchedPrimes (by norm_num : (0:ℝ) ≤ 1)).mp (h 1 le_rfl hT)
    have h₂ := (mem_stretchedPrimes (zero_le_one.trans hT)).mp (h _ hT le_rfl)
    exact ⟨h₁.1,h₂.2.1,(Nat.cast_le (α := ℝ)).mp (by simpa only [one_mul] using h₁.2.2)⟩

end FormalDerivativeRiemann.Dedekind
