import FormalDerivativeRiemann.DedekindFrobSparseCapacity
import FormalDerivativeElementary.FiberPairBudget

/-! Center the negative logarithmic derivative on the actual integer cells.
At odd endpoints their logarithmic widths telescope exactly to log 2. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {P : ℚ[X]}

def dyadicCells (p : ℕ) : Finset ℕ := Ico (p / 2 + 1) (p + 1)

theorem mem_dyadicCells {k p : ℕ} : k ∈ dyadicCells p ↔ p < 2*k ∧ k ≤ p := by
  rw [dyadicCells, mem_Ico]
  omega

theorem dyadicCells_eq {p : ℕ} (hp : 0 < p) :
    dyadicCells p = scaledInterval 1 2 (2 / (p:ℝ)) := by
  ext k
  rw [mem_dyadicCells, mem_primeEndpoint (by norm_num : (1:ℝ) < 2) hp]
  exact_mod_cast Iff.rfl

noncomputable def logCell (k : ℕ) : ℝ :=
  Real.log ((k+1 : ℕ) : ℝ) - Real.log k

theorem dyadicCells_log_sum {p : ℕ} (ho : Odd p) :
    ∑ k ∈ dyadicCells p, logCell k = Real.log 2 := by
  have hle : p/2+1 ≤ p+1 := by omega
  have he : p+1 = 2*(p/2+1) := by obtain ⟨n,hn⟩ := ho; omega
  unfold dyadicCells logCell
  rw [sum_Ico_eq_sub _ hle, sum_range_sub (fun k : ℕ => Real.log (k:ℝ)),
    sum_range_sub (fun k : ℕ => Real.log (k:ℝ)), sub_sub_sub_cancel_right, he,
    Nat.cast_mul, Real.log_mul (by norm_num) (by positivity), add_sub_cancel_right]
  norm_num

noncomputable def centeredCell (P : ℚ[X]) (g : P.Gal) (k : ℕ) : ℝ :=
  generatorLogWeight g k - logCell k / Fintype.card P.Gal

theorem centeredCell_sum (g : P.Gal) {p : ℕ} (ho : Odd p) :
    ∑ k ∈ dyadicCells p, centeredCell P g k =
      primeEndpointSum g 2 p - Real.log 2 / Fintype.card P.Gal := by
  have hp : 0 < p := by obtain ⟨n,hn⟩ := ho; omega
  simp only [centeredCell, sum_sub_distrib, ← sum_div, dyadicCells_log_sum ho]
  rw [dyadicCells_eq hp]
  rfl

theorem logCell_bounds {k : ℕ} (hk : 0 < k) :
    logCell k ∈ Set.Icc 0 (1 / (k:ℝ)) := by
  have hk' : 0 < (k:ℝ) := by positivity
  refine ⟨sub_nonneg.mpr (Real.log_le_log hk' (by exact_mod_cast Nat.le_succ k)),?_⟩
  rw [logCell, ← Real.log_div (by positivity) hk'.ne', Nat.cast_add, Nat.cast_one]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  rw [add_div,div_self hk'.ne']
  ring

theorem centeredCell_bound (g : P.Gal) {p k : ℕ} (hp : 0 < p) (hk : k ∈ dyadicCells p) :
    |centeredCell P g k| ≤ 2 * (Real.log p + 1) / p := by
  obtain ⟨hl,hu⟩ := mem_dyadicCells.mp hk
  have hk0 : 0 < k := by omega
  have hk' : 0 < (k:ℝ) := by positivity
  have hp' : 0 < (p:ℝ) := by positivity
  have hr : (p:ℝ) ≤ 2*k := by exact_mod_cast hl.le
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp)
  have hd : 1 ≤ (Fintype.card P.Gal : ℝ) := by exact_mod_cast Fintype.card_pos
  have h0 := (logCell_bounds hk0).1
  have hlc := (div_le_self h0 hd).trans (logCell_bounds hk0).2
  have hw : generatorLogWeight g k ≤ Real.log p / k := by
    by_cases hpr : k.Prime
    · exact (generatorLogWeight_mem g hpr).2.trans
        (div_le_div_of_nonneg_right (Real.log_le_log hk' (Nat.cast_le.mpr hu)) hk'.le)
    · exact (le_of_not_gt (fun h => hpr (generatorLogWeight_prime h))).trans (by positivity)
  rw [centeredCell, le_div_iff₀ hp', show ∀ x : ℝ, |x| * (p:ℝ) = |x * p| from
    fun x => by rw [abs_mul,abs_of_pos hp'], abs_le]
  constructor
  · have hpos := generatorLogWeight_nonneg g k
    have aux := (mul_le_mul_of_nonneg_left hr
      (div_nonneg h0 (Nat.cast_nonneg (Fintype.card P.Gal))))
    linarith only [aux,(le_div_iff₀ hk').mp hlc,mul_nonneg hpos hp'.le,hlog]
  · have aux := mul_le_mul_of_nonneg_left hr (generatorLogWeight_nonneg g k)
    have hpos := mul_nonneg (div_nonneg h0 (Nat.cast_nonneg (Fintype.card P.Gal))) hp'.le
    linarith only [aux,(le_div_iff₀ hk').mp hw,hpos]

theorem centeredCell_diagonal (g : P.Gal) {p : ℕ} (hp : 0 < p) :
    ∑ k ∈ dyadicCells p, (centeredCell P g k)^2 ≤ 4 * (Real.log p + 1)^2 / p := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hc : (dyadicCells p).card ≤ p := by
    rw [dyadicCells,Nat.card_Ico]
    omega
  calc
    _ ≤ ∑ _k ∈ dyadicCells p, (2 * (Real.log p + 1) / p)^2 := by
      refine sum_le_sum fun k hk => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (centeredCell_bound g hp hk) _
    _ ≤ (p:ℝ) * (2 * (Real.log p + 1) / p)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _)
    _ = _ := by field_simp; ring

end FormalDerivativeRiemann.Dedekind
