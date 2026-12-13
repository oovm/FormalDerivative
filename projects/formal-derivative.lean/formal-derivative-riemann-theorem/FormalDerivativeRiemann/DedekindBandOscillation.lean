import FormalDerivativeRiemann.DedekindBandRecord

/-! A right-strip zero forces arbitrarily large deviations in the prime price on comparable intervals. Positive prime weights give one-sided stability of the endpoints. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeBand_oscillation {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧ ∃ i, n/2 ≤ i ∧ i ≤ n ∧
      C * (n:ℝ)^(a-1) < |primeBandError K i - primeBandError K (n/2)| := by
  obtain ⟨n,hn,hn2,hbig⟩ := splitResidual_record K hz hlt ha hρ (2*C + bandLoss K) N
  refine ⟨n,hn,hn2,?_⟩
  by_contra! h
  have h' := primeBand_recover K (by omega : 0 < n/2) (by omega : n/2 ≤ n)
    (by omega) h
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp := zero_lt_one.trans_le h1
  have he : (2:ℝ)*n*(C*(n:ℝ)^(a-1)) = 2*C*(n:ℝ)^a := by
    rw [Real.rpow_sub_one hp.ne']
    field_simp
  rw [he] at h'
  have hu := le_mul_of_one_le_right (bandLoss_pos K).le (Real.one_le_rpow h1
    (by linarith : 0 ≤ a))
  linarith only [hbig,h',hu]

theorem primeBand_formula {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    primeBandError K n - primeBandError K m =
      (∑ p ∈ Nat.primesLE n \ Nat.primesLE m, splitWeight K p * ((p:ℝ)-1)/(p:ℝ)^2) -
        Real.log ((n:ℝ)/m) := by
  have hsub : Nat.primesLE m ⊆ Nat.primesLE n := by
    intro p hp
    obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans hn,hp'⟩
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hm.trans_le hn)
  rw [primeBandError,primeBandError,sum_sdiff_eq_sub hsub,Real.log_div hp.ne' (by positivity)]
  ring

theorem primeBand_drift {m n : ℕ} (hm : 0 < m) (hn : m ≤ n) :
    primeBandError K m - primeBandError K n ≤ ((n:ℝ)-m)/m := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (hm.trans_le hn)
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hw : 0 ≤ ∑ p ∈ Nat.primesLE n \ Nat.primesLE m,
      splitWeight K p * ((p:ℝ)-1)/(p:ℝ)^2 := by
    refine sum_nonneg fun p h => ?_
    have hpr := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h).1).2
    exact div_nonneg (mul_nonneg (splitWeight_nonneg K hpr)
      (sub_nonneg.mpr (by exact_mod_cast hpr.one_le))) (sq_nonneg _)
  rw [sub_div,div_self hmp.ne']
  linarith only [primeBand_formula K hm hn,hw,Real.log_le_sub_one_of_pos (div_pos hp hmp)]

end FormalDerivativeRiemann.Dedekind
