import FormalDerivativeRiemann.DedekindPrimeDeficit

/-! Only primes strictly between the two endpoints contribute. The
quantity tested for a fixed pair is independent of the surrounding band. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

variable {p q : ℕ}

noncomputable def primePairCut (K : Type*) [Field K] [NumberField K] (b : ℝ) (p q : ℕ) : ℝ :=
  (Real.log q - (Real.log p+b)) * b -
    ∑ r ∈ (Finset.Ioo p q).filter Nat.Prime,
      (min (Real.log q) (Real.log r+b) - max (Real.log p+b) (Real.log r)) * linearLogWeight K r

theorem signedDeficit_prime_eq (K : Type*) [Field K] [NumberField K] (hp : p.Prime)
    (hq : q.Prime) (hb : 0 ≤ b) (hpq : Real.log p+b ≤ Real.log q) :
    signedDeficit K b (Real.log p+b) (Real.log q) = primePairCut K b p q := by
  let L := Real.log p + b
  let U := Real.log q
  let T := (L+U)/2
  let D := (U-L)/2
  have hl : T-D = L := by unfold T D; ring
  have hu : T+D = U := by unfold T D; ring
  have h₁ : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have h₂ : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  rw [signedDeficit_eq_cut K hb hl.le hpq hu.ge,deficitCut,primePairCut]
  congr 1
  let S := (Finset.Ioo p q).filter Nat.Prime
  have hsub : S ⊆ deficitPrimes b T D := by
    intro r hr
    obtain ⟨hr',hrp⟩ := mem_filter.mp hr
    obtain ⟨hpr,hrq⟩ := mem_Ioo.mp hr'
    have h₃ : 0 < (r : ℝ) := by exact_mod_cast hrp.pos
    have hx := Real.log_lt_log h₁ (show (p:ℝ) < r by exact_mod_cast hpr)
    have hy := Real.log_lt_log h₃ (show (r:ℝ) < q by exact_mod_cast hrq)
    unfold L at hl
    unfold U at hu
    exact mem_logBandPrimes.mpr ⟨hrp,abs_le.mpr
      ⟨by linarith only [hl,hx],by linarith only [hu,hy,hb]⟩⟩
  rw [← sum_subset hsub (f := fun r : ℕ =>
    max (min (Real.log q) (Real.log r+b) - max (Real.log p+b) (Real.log r)) 0 *
      linearLogWeight K r) (by
    intro r hr hn
    have hrp := (mem_logBandPrimes.mp hr).1
    have h₃ : 0 < (r : ℝ) := by exact_mod_cast hrp.pos
    have hle : min (Real.log q) (Real.log r+b) ≤ max (Real.log p+b) (Real.log r) := by
      by_cases h : p < r
      · have hqr : q ≤ r := le_of_not_gt (fun h' => hn
          (mem_filter.mpr ⟨mem_Ioo.mpr ⟨h,h'⟩,hrp⟩))
        exact (min_le_left _ _).trans ((Real.log_le_log h₂
          (by exact_mod_cast hqr : (q:ℝ) ≤ r)).trans (le_max_right _ _))
      · have hrp' : r ≤ p := le_of_not_gt h
        exact (min_le_right _ _).trans ((add_le_add_left
          (Real.log_le_log h₃ (by exact_mod_cast hrp' : (r:ℝ) ≤ p)) b).trans (le_max_left _ _))
    rw [max_eq_right (sub_nonpos.mpr hle),zero_mul])]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hr',hrp⟩ := mem_filter.mp hr
  obtain ⟨hpr,hrq⟩ := mem_Ioo.mp hr'
  have h₃ : 0 < (r : ℝ) := by exact_mod_cast hrp.pos
  have hx := Real.log_lt_log h₁ (show (p:ℝ) < r by exact_mod_cast hpr)
  have hy := Real.log_lt_log h₃ (show (r:ℝ) < q by exact_mod_cast hrq)
  rw [max_eq_left (sub_nonneg.mpr (max_le (le_min hpq (by linarith only [hx]))
    (le_min hy.le (le_add_of_nonneg_right hb))))]

end FormalDerivativeRiemann.Dedekind
