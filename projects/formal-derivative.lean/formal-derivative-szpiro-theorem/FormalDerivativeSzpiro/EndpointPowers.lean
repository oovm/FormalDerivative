import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A small relative difference with two disjoint, fixed prime supports. -/
namespace FormalDerivative.Szpiro.Endpoint

theorem log_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      |Real.log ((2:ℝ)^n) - Real.log ((3:ℝ)^m)| < ε := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let δ := min ε (Real.log 2)
  have hδ : 0 < δ := lt_min hε h2
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log 3 / δ)
  have hN0 : 0 < N := by
    exact_mod_cast (lt_trans (by positivity : (0:ℝ) < Real.log 3 / δ) hN)
  obtain ⟨j,k,hk,_,h⟩ := Real.exists_int_int_abs_mul_sub_le
    (Real.log 2 / Real.log 3) hN0
  have hnear : |(k:ℝ)*Real.log 2 - (j:ℝ)*Real.log 3| < δ := by
    have he : (k:ℝ)*Real.log 2 - (j:ℝ)*Real.log 3 =
        ((k:ℝ)*(Real.log 2 / Real.log 3) - j)*Real.log 3 := by field_simp
    rw [he,abs_mul,abs_of_pos h3]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h h3.le)
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hδ).mp hN]
  have hj : 0 < j := by
    by_contra! hj
    have h1 : (1:ℝ) ≤ k := by exact_mod_cast (hk : 1 ≤ k)
    have h0 : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    linarith [(abs_lt.mp hnear).2,show δ ≤ Real.log 2 from min_le_right _ _,
      mul_le_mul_of_nonneg_right h1 h2.le,mul_nonpos_of_nonpos_of_nonneg h0 h3.le]
  refine ⟨k.toNat,j.toNat,by omega,by omega,?_⟩
  have hk' : (k.toNat : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
  have hj' : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg hj.le
  rw [Real.log_pow,Real.log_pow,hk',hj']
  exact hnear.trans_le (min_le_left _ _)

theorem close_powers {K : ℝ} (hK : 0 < K) :
    ∃ n m : ℕ, 0 < n ∧ 0 < m ∧
      K * |(2:ℝ)^n - 3^m| < (2:ℝ)^n ∧ K * |(2:ℝ)^n - 3^m| < (3:ℝ)^m := by
  have he : 0 < Real.log (1+1/K) := Real.log_pos (by simpa using (one_div_pos.mpr hK))
  obtain ⟨n,m,hn,hm,h⟩ := log_approx he
  have aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
      (ha : Real.log x - Real.log y < Real.log (1+1/K)) : K*(x-y) < y := by
    rw [← Real.log_div hx.ne' hy.ne',Real.log_lt_log_iff (by positivity) (by positivity),
      div_lt_iff₀ hy] at ha
    field_simp at ha
    linarith
  obtain ⟨ha,hb⟩ := abs_lt.mp h
  have h₁ := aux (by positivity) (by positivity) hb
  have h₂ := aux (x := (3:ℝ)^m) (y := (2:ℝ)^n) (by positivity) (by positivity) (by linarith)
  refine ⟨n,m,hn,hm,?_⟩
  rcases le_total ((3:ℝ)^m) ((2:ℝ)^n) with hxy|hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact ⟨h₁.trans_le hxy,h₁⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
    exact ⟨h₂,h₂.trans_le hxy⟩

end FormalDerivative.Szpiro.Endpoint
