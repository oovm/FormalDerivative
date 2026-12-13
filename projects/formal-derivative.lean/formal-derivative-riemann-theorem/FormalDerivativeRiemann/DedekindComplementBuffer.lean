import FormalDerivativeRiemann.DedekindComplementGlobal

/-! Compare the complete Euler errors, including higher residue degrees and all prime powers, on the same real scale. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeError_distance {a : ℝ} (ha : 1/2 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |(primeError K n).re - splitResidual K n| ≤ C * (n:ℝ)^a := by
  obtain ⟨B,hB,hb⟩ := ((higherDegreeMass_isBigO K ha.le).add (higherSum_isBigO K ha)).exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb.bound
  let f (n : ℕ) := |(primeError K n).re - splitResidual K n|
  let H := ∑ i ∈ range N, f i
  refine ⟨max B H,hB.le.trans (le_max_left _ _),fun n hn => ?_⟩
  rcases le_or_gt N n with hl|hl
  · have hh := hN n hl
    change ‖(higherDegreeMass K n : ℂ) + higherSum K n‖ ≤ B * ‖(n:ℝ)^a‖ at hh
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)^a)] at hh
    rw [primeError_split,thetaError_degrees,degreeOneError_real,add_assoc,add_re,ofReal_re,
      splitResidual,add_sub_cancel_left]
    exact ((Complex.abs_re_le_norm _).trans hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hs : f n ≤ H := single_le_sum (f := f) (fun i _ => abs_nonneg _) (mem_range.mpr hl)
  exact (hs.trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right (hB.le.trans (le_max_left _ _))
      (Real.one_le_rpow (by exact_mod_cast hn) (by linarith)))

theorem complementStep_upper {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (complementBand K) a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t →
      (Module.finrank ℚ K:ℝ) * (primeStep ℚ t).re - (primeStep K t).re ≤ B * t^a := by
  obtain ⟨D,hD,hd⟩ := complementResidual_global_upper K (by linarith : 0 < a) ha' h
  obtain ⟨U,hU,hu⟩ := primeError_distance ℚ ha
  obtain ⟨V,hV,hv⟩ := primeError_distance K ha
  let d : ℝ := Module.finrank ℚ K
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨D+d*U+V,by positivity,fun t ht => ?_⟩
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans ht))
      (by linarith : 0 ≤ a)) (by positivity : 0 ≤ D+d*U+V))
  have hc := hd _ hn
  have hq := mul_le_mul_of_nonneg_left (abs_le.mp (hu _ hn)).2 hd₀
  have hk := (abs_le.mp (hv _ hn)).1
  unfold complementResidual at hc
  simp only [primeStep,d] at hq ⊢
  linarith only [hc,hq,hk]

end FormalDerivativeRiemann.Dedekind
