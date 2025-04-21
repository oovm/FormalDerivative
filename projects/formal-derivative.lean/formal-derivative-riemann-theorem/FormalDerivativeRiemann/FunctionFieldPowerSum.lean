import FormalDerivativeRiemann.QuadraticFamily
import Mathlib.Analysis.SpecificLimits.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 幂和增长引理：整塔一致界推出尖锐根模长

设 `α, β : ℂ` 满足 `αβ = q`（`q > 0`）。若对某个与 `r` 无关的常数 `C ≥ 0`，

`‖α^r + β^r‖ ≤ C·(√q)^r`（所有 `r ≥ 1`），

则 `‖α‖ = ‖β‖ = √q`。

证明是初等的增长比较：设 `x = ‖α‖/√q`。若 `x > 1`，则
`‖α^r+β^r‖ ≥ ‖α‖^r − ‖β‖^r = (√q)^r(x^r − x^{-r})`，取 `x^r > C + 1` 的矛盾；
若 `x < 1`，对调 `α, β` 同理。于是 `x = 1`。

这条引理把“对整座扩域塔一致的平方根估计”转化为基域二次根的尖锐模长，
是 `familyL` 临界线论证的输入接口。
-/

namespace FormalDerivativeRiemann

open scoped BigOperators

/-- **幂和增长引理**：一致幂和界推出 `‖α‖ = √q`。 -/
theorem norm_eq_sqrt_of_uniform_powerSum {α β : ℂ} {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hprod : α * β = (q : ℂ))
    (hbound : ∀ r : ℕ, 1 ≤ r → ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt q) ^ r) :
    ‖α‖ = Real.sqrt q := by
  have hq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hprod
    exact hq.ne' (Complex.ofReal_eq_zero.mp hprod.symm)
  have hnorm_prod : ‖α‖ * ‖β‖ = q := by
    rw [← norm_mul, hprod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  -- 主导根论证
  have key : ∀ {γ δ : ℂ}, γ * δ = (q : ℂ) →
      (∀ r : ℕ, 1 ≤ r → ‖γ ^ r + δ ^ r‖ ≤ C * (Real.sqrt q) ^ r) →
      1 < ‖γ‖ / Real.sqrt q → False := by
    intro γ δ hprodγ hboundγ hratio
    set x : ℝ := ‖γ‖ / Real.sqrt q with hxdef
    have hxpos : 0 < x := by
      have hγ0 : γ ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hprodγ
        exact hq.ne' (Complex.ofReal_eq_zero.mp hprodγ.symm)
      exact div_pos (norm_pos_iff.mpr hγ0) hq0
    obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (C + 1) hratio
    have hr1 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with h0 | hpos
      · subst h0
        norm_num at hr
        linarith
      · exact hpos
    have hxr1 : (1 : ℝ) ≤ x ^ r := one_le_pow₀ hratio.le
    have hγ_eq : ‖γ‖ = x * Real.sqrt q := by
      rw [hxdef]
      field_simp [hq0.ne']
    have hδ_eq : ‖δ‖ = Real.sqrt q / x := by
      have hprod_norm : ‖γ‖ * ‖δ‖ = q := by
        rw [← norm_mul, hprodγ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      rw [hγ_eq] at hprod_norm
      rw [eq_div_iff hxpos.ne']
      have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
      nlinarith [hprod_norm, hsq, hq0.le, hxpos.le, norm_nonneg δ]
    have hγr : ‖γ‖ ^ r = x ^ r * (Real.sqrt q) ^ r := by
      rw [hγ_eq, mul_pow]
    have hδr : ‖δ‖ ^ r = (Real.sqrt q) ^ r / x ^ r := by
      rw [hδ_eq, div_pow]
    have hlow : ‖γ ^ r + δ ^ r‖ ≥ ‖γ‖ ^ r - ‖δ‖ ^ r := by
      have h := norm_add_le (γ ^ r + δ ^ r) (-(δ ^ r))
      rw [add_neg_cancel_right, norm_neg, norm_pow, norm_pow] at h
      linarith
    have hpos : 0 < (Real.sqrt q) ^ r := pow_pos hq0 r
    have hgt : C * (Real.sqrt q) ^ r < ‖γ ^ r + δ ^ r‖ := by
      have hCx : C < x ^ r - 1 := by linarith
      have h1 : C * (Real.sqrt q) ^ r < (x ^ r - 1) * (Real.sqrt q) ^ r :=
        mul_lt_mul_of_pos_right hCx hpos
      have h2 : (x ^ r - 1) * (Real.sqrt q) ^ r ≤ ‖γ‖ ^ r - ‖δ‖ ^ r := by
        rw [hγr, hδr]
        have hxrpos : 0 < x ^ r := pow_pos hxpos r
        have hle : (Real.sqrt q) ^ r / x ^ r ≤ (Real.sqrt q) ^ r := by
          rw [div_le_iff₀ hxrpos]
          nlinarith [hpos, hxr1]
        nlinarith
      linarith
    linarith [hboundγ r hr1]
  rcases lt_trichotomy (‖α‖ / Real.sqrt q) 1 with hlt | heq | hgt
  · -- `α` 不是主导根：交换角色
    have hβnorm : ‖β‖ = q / ‖α‖ := by
      have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
      field_simp [hαpos.ne']
      linarith [hnorm_prod]
    have hβratio : 1 < ‖β‖ / Real.sqrt q := by
      rw [hβnorm, lt_div_iff₀ hq0]
      have hlt' : ‖α‖ < Real.sqrt q := by
        rwa [div_lt_one hq0] at hlt
      have hαpos : 0 < ‖α‖ := norm_pos_iff.mpr hα0
      field_simp
      nlinarith [hq0, hαpos, Real.sq_sqrt hq.le]
    have hprod' : β * α = (q : ℂ) := by rw [mul_comm, hprod]
    have hbound' : ∀ r : ℕ, 1 ≤ r → ‖β ^ r + α ^ r‖ ≤ C * (Real.sqrt q) ^ r := by
      intro r hr
      rw [add_comm]
      exact hbound r hr
    exact False.elim (key hprod' hbound' hβratio)
  · exact (div_eq_one_iff_eq hq0.ne').mp heq
  · exact False.elim (key hprod hbound hgt)

/-- `‖β‖ = √q` 的对称版本。 -/
theorem norm_eq_sqrt_of_uniform_powerSum' {α β : ℂ} {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C) (hprod : α * β = (q : ℂ))
    (hbound : ∀ r : ℕ, 1 ≤ r → ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt q) ^ r) :
    ‖β‖ = Real.sqrt q := by
  have hprod' : β * α = (q : ℂ) := by rw [mul_comm, hprod]
  have hbound' : ∀ r : ℕ, 1 ≤ r → ‖β ^ r + α ^ r‖ ≤ C * (Real.sqrt q) ^ r := by
    intro r hr
    rw [add_comm]
    exact hbound r hr
  exact norm_eq_sqrt_of_uniform_powerSum hq hC hprod' hbound'

/-- **整塔界推出二次 L 多项式的根模长**：若 `α, β` 是 `1 - a u + q u²` 的逆根，
且幂和对某个与 `r` 无关的 `C` 一致有界，则每个根满足 `‖u‖² = q⁻¹`。 -/
theorem familyL_root_normSq_of_uniform_powerSum {q a C : ℝ} {α β : ℂ}
    (hq : 0 < q) (hC : 0 ≤ C)
    (hαβ : α * β = (q : ℂ)) (hsum : α + β = (a : ℂ))
    (hbound : ∀ r : ℕ, 1 ≤ r → ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt q) ^ r) :
    ∀ u : ℂ, familyL q a u = 0 → ‖u‖ ^ 2 = (q : ℝ)⁻¹ := by
  have hαnorm : ‖α‖ = Real.sqrt q :=
    norm_eq_sqrt_of_uniform_powerSum hq hC hαβ hbound
  have hβnorm : ‖β‖ = Real.sqrt q :=
    norm_eq_sqrt_of_uniform_powerSum' hq hC hαβ hbound
  have hq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hαβ
    exact hq.ne' (Complex.ofReal_eq_zero.mp hαβ.symm)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hαβ
    exact hq.ne' (Complex.ofReal_eq_zero.mp hαβ.symm)
  intro u hu
  have hfac : (1 - α * u) * (1 - β * u) = familyL q a u := by
    unfold familyL
    rw [← hαβ, ← hsum]
    push_cast
    ring
  rw [← hfac] at hu
  rcases mul_eq_zero.mp hu with h | h
  · have huα : u = α⁻¹ := by
      have h1 : α * u = 1 := by
        have := sub_eq_zero.mp h
        exact this.symm
      exact eq_inv_of_mul_eq_one_right h1
    rw [huα, norm_inv, hαnorm]
    rw [inv_pow, Real.sq_sqrt hq.le]
  · have huβ : u = β⁻¹ := by
      have h1 : β * u = 1 := by
        have := sub_eq_zero.mp h
        exact this.symm
      exact eq_inv_of_mul_eq_one_right h1
    rw [huβ, norm_inv, hβnorm]
    rw [inv_pow, Real.sq_sqrt hq.le]

/-- **整塔界推出临界线**：`1 - a u + q u²` 的根 `u = q^{-s}` 满足 `Re s = 1/2`。 -/
theorem familyL_critical_line_of_uniform_powerSum {q a C : ℝ} {α β : ℂ}
    (hq : 1 < q) (hC : 0 ≤ C)
    (hαβ : α * β = (q : ℂ)) (hsum : α + β = (a : ℂ))
    (hbound : ∀ r : ℕ, 1 ≤ r → ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt q) ^ r)
    {u s : ℂ} (hu : familyL q a u = 0) (hs : u = (q : ℂ) ^ (-s)) :
    s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have hαnorm : ‖α‖ = Real.sqrt q :=
    norm_eq_sqrt_of_uniform_powerSum hq0 hC hαβ hbound
  have hβnorm : ‖β‖ = Real.sqrt q :=
    norm_eq_sqrt_of_uniform_powerSum' hq0 hC hαβ hbound
  have hsum_norm : ‖(a : ℂ)‖ ≤ 2 * Real.sqrt q := by
    rw [← hsum]
    calc ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
      _ = 2 * Real.sqrt q := by rw [hαnorm, hβnorm]; ring
  have ha2 : a ^ 2 ≤ 4 * q := by
    have h1 : ‖(a : ℂ)‖ = |a| := by simp
    have h2 : |a| ≤ 2 * Real.sqrt q := by rwa [h1] at hsum_norm
    have h2sq : |a| ^ 2 ≤ (2 * Real.sqrt q) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg a) h2 2
    rw [sq_abs] at h2sq
    have h3 : (2 * Real.sqrt q) ^ 2 = 4 * q := by
      rw [mul_pow, Real.sq_sqrt hq0.le]
      ring
    linarith
  exact familyL_critical_line hq ha2 hu hs

end FormalDerivativeRiemann
