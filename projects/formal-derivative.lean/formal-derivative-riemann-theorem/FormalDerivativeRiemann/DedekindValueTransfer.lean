import FormalDerivativeRiemann.DedekindValueWindow

/-!
# 两个几何比同时小于一，样本偏差可由任意严格的增量余量吸收
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem sampling_loss_budget {c g h : ℝ} (hc : 4 < c) (hg : 0 < g)
    (hgh : g < h) (hh : h < 1/2) :
    ∀ᶠ n : ℕ in atTop,
      (n.factorial:ℝ)/(c-1+h)^(n+1) +
        1/(2:ℝ)^(n+1) * (n.factorial/(c-1)^(n+1)) ≤ n.factorial/(c-1+g)^(n+1) := by
  have hu : 0 < c-1 := by linarith
  have hv : 0 < c-1+g := by linarith
  have hw : 0 < c-1+h := by linarith
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hv.le hw.le)
    ((div_lt_one hw).mpr (by linarith))
  have hb := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg hv.le (by positivity : 0 ≤ 2*(c-1)))
    ((div_lt_one (by positivity : 0 < 2*(c-1))).mpr (by linarith))
  have ht := (ha.add hb).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)+0 < 1))] with n hn
  have he : ((c-1+g)/(c-1+h))^(n+1) + ((c-1+g)/(2*(c-1)))^(n+1) ≤ 1 := le_of_lt hn
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right
    (by positivity : 0 ≤ (n.factorial:ℝ)/(c-1+g)^(n+1)) he)
  rw [div_pow,div_pow,mul_pow]
  field_simp
  <;> ring

def ValueGain (P : ℤ[X]) (c g : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (n.factorial:ℝ)/(c-1)^(n+1) - n.factorial/(c-1+g)^(n+1) ≤
    valueWindow P c n

theorem valueGain_of_polynomialGain {P : ℤ[X]} {c g h : ℝ} (hc : 4 < c) (hg : 0 < g)
    (hgh : g < h) (hh : h < 1/2) (hP : PolynomialGain P c h) : ValueGain P c g := by
  filter_upwards [hP,sampling_loss_budget hc hg hgh hh] with n hn he
  have h₁ : 0 ≤ 1 - 1/(2:ℝ)^(n+1) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have h₂ : 0 < c-1+h := by linarith
  have h₃ : 0 ≤ 1/(2:ℝ)^(n+1) * (n.factorial/(c-1+h)^(n+1)) := by positivity
  exact le_trans (by linarith only [he,h₃])
    ((mul_le_mul_of_nonneg_left hn h₁).trans (valueWindow_lower P c n))

theorem polynomialGain_of_valueGain {P : ℤ[X]} {c g : ℝ} (h : ValueGain P c g) :
    PolynomialGain P c g :=
  h.mono fun n hn => hn.trans (valueWindow_le P c n)

end FormalDerivativeRiemann.Dedekind
