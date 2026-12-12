import FormalDerivativeRiemann.UnsignedMoebiusWindow

/-!
# 把平衡修正分摊回每个分母，逐项保留符号
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


noncomputable def residueRatio (n d : ℕ) : ℝ := ((n%d : ℕ) : ℝ) / d

theorem residueRatio_bounds (n d : ℕ) : 0 ≤ residueRatio n d ∧ residueRatio n d < 1 := by
  by_cases h : d = 0
  · simp [h, residueRatio]
  have hd : 0 < d := Nat.pos_of_ne_zero h
  unfold residueRatio
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.mod_lt n hd)⟩

theorem residueRatio_cast (n d : ℕ) :
    (residueRatio n d : ℂ) = (n : ℂ) / d - ((n/d : ℕ) : ℂ) := by
  by_cases h : d = 0
  · simp [h, residueRatio]
  have he : (d : ℂ) * ((n/d : ℕ) : ℂ) + ((n%d : ℕ) : ℂ) = n := by
    exact_mod_cast Nat.div_add_mod n d
  rw [residueRatio, ofReal_div, ofReal_natCast, ofReal_natCast]
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h
  field_simp
  linear_combination he

/-- d=0 单列常数，其余项中的平衡系数都来自同一个 d。 -/
noncomputable def signedCell (L n d : ℕ) : ℝ :=
  if d = 0 then 1 - residueRatio n L else
    (ArithmeticFunction.moebius d : ℝ) *
      (residueRatio n d - residueRatio n L * residueRatio L d)

theorem signedCell_abs_le (L n d : ℕ) : |signedCell L n d| ≤ 1 := by
  have hr := residueRatio_bounds n L
  unfold signedCell
  split
  · rw [abs_le]; constructor <;> linarith [hr.1, hr.2]
  have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  have hn := residueRatio_bounds n d
  have hl := residueRatio_bounds L d
  have hp := mul_nonneg hr.1 hl.1
  have hu := (mul_le_of_le_one_right hr.1 hl.2.le).trans hr.2.le
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) hm).trans
  rw [abs_le]
  constructor <;> linarith [hn.1,hn.2]

theorem muResidual_fractional (N n : ℕ) :
    muResidual N n = 1 + (∑ d ∈ Icc 1 (N+1), gridMu d * (residueRatio n d : ℂ)) -
      gridCorrection N * (residueRatio n (N+1) : ℂ) := by
  have h : (∑ d ∈ Icc 1 (N+1), gridMu d * (residueRatio n d : ℂ)) =
      (n : ℂ) * muHarmonic (N+1) -
        (∑ d ∈ Icc 1 (N+1), gridMu d * ((n/d : ℕ) : ℂ)) := by
    rw [muHarmonic, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    rw [residueRatio_cast]; ring
  rw [muResidual_formula, h, residueRatio_cast, gridCorrection_harmonic]
  have hp : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  rw [Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem muResidual_eq_signedCell (N n : ℕ) :
    muResidual N n = ((∑ d ∈ Icc 0 (N+1), signedCell (N+1) n d : ℝ) : ℂ) := by
  have he : Icc 0 (N+1) = insert 0 (Icc 1 (N+1)) := by
    ext d; simp; omega
  rw [muResidual_fractional, gridCorrection_mod, he, sum_insert (by simp), ofReal_add, ofReal_sum]
  have ht : (∑ d ∈ Icc 1 (N+1), (signedCell (N+1) n d : ℂ)) =
      (∑ d ∈ Icc 1 (N+1), gridMu d * (residueRatio n d : ℂ)) -
      (∑ d ∈ Icc 1 (N+1), gridMu d * (((N+1)%d : ℕ) : ℂ) / d) *
        (residueRatio n (N+1) : ℂ) := by
    rw [sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by have := (mem_Icc.mp hd).1; omega
    simp only [signedCell, ite_eq_right hd0, gridMu, residueRatio]
    push_cast
    ring
  rw [ht, signedCell, ite_eq_left rfl, ofReal_sub, ofReal_one]
  ring

end FormalDerivativeRiemann.ClassicalZeta
