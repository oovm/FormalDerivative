import FormalDerivativeRiemann.BombieriAux
import FormalDerivativeRiemann.GeneralCubicEuler
import FormalDerivativeRiemann.GeneralCubicMixedClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Bombieri 界的偶数层塔与尖锐根模长

`BombieriAux` 在 `#F = p^{2μ}` 的域上给出双侧仿射点数界
`|N_aff − #F| ≤ 3√#F`。本文件把它接到常域塔的偶数层：

* `BQ_two_mul_le_of_bombieri`：`#k = p^m`、`p ≠ 2`、`#k ≥ 5`、`deg f = 3` 时，
  对每个 `s ≥ 1`，`‖BQ (chiResC f) (2s)‖ ≤ 3 (#k)^s`。
  证明在第 `2s` 层 `F_{q^{2s}}` 上用 Bombieri 界，并经
  `Naff_aeval_sub_card_eq_BQ` 把仿射点数偏差读成 `BQ`。

* `norm_eq_sqrt_of_even_powerSum`：若 `αβ = q` 且偶数层幂和
  `‖α^{2s}+β^{2s}‖` 对 `s` 一致有界，则 `‖α‖ = √q`。
  对 `α², β²` 用 `FunctionFieldPowerSum` 的增长引理（其“基域大小”为 `q²`）。

* `quadratic_root_normSq_of_even_powerSum`：`1 + a u + q u²` 的根满足
  `‖u‖² = q⁻¹`；`critical_line_of_root_normSq`：`u = q^{-s}` 时 `Re s = 1/2`。

* `Lmixed_root_normSq_of_bombieri`、`Lmixed_critical_line_of_bombieri`：
  对首一三次 `f`（`A_2 = q`，从而 `L(u)=1+A_1u+qu²`）组装上述两步，
  得到**一般三次曲线的无条件尖锐根模长与临界线**（特征无关，
  仅要求 `#k` 为 `p^m`，这对方程层自动成立）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

/-! ## 偶数层 Bombieri 界 -/

section EvenLayer

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **偶数层的 Bombieri 界**：`#k = p^m`、`p ≠ 2`、`deg f = 3`，
且 `5 ≤ p^(m*s)` 时，`‖BQ (chiResC f) (2s)‖ ≤ 3 (#k)^s`。 -/
theorem BQ_two_mul_le_of_bombieri_pow {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hdeg : f.natDegree = 3) (s : ℕ) (hs : 1 ≤ s)
    (he : 5 ≤ p ^ (m * s)) :
    ‖BQ (chiResC f) (2 * s)‖ ≤ 3 * (Fintype.card k : ℝ) ^ s := by
  classical
  haveI : NeZero (2 * s) := ⟨by omega⟩
  haveI : Fintype (FiniteField.Extension k p (2 * s)) := Fintype.ofFinite _
  haveI : DecidableEq (FiniteField.Extension k p (2 * s)) := Classical.decEq _
  haveI : CharP (FiniteField.Extension k p (2 * s)) p :=
    (Algebra.charP_iff (ZMod p) (FiniteField.Extension k p (2 * s)) p).mp (ZMod.charP p)
  -- 层的大小与特征无关地读作 `q^{2s}`
  have hcardE : Fintype.card (FiniteField.Extension k p (2 * s))
      = Fintype.card k ^ (2 * s) := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := k) (p := p) (n := 2 * s),
      ← Nat.card_eq_fintype_card]
  have hcardE' : Fintype.card (FiniteField.Extension k p (2 * s)) = p ^ (2 * (m * s)) := by
    rw [hcardE, hcardk, ← pow_mul]
    congr 1
    ring
  -- 把 `f` 搬到第 `2s` 层
  set g : (FiniteField.Extension k p (2 * s))[X] :=
    f.map (algebraMap k (FiniteField.Extension k p (2 * s))) with hg
  have hdegE : g.natDegree = 3 := by
    rw [hg, Polynomial.natDegree_map, hdeg]
  have hb := CFunc.affCount_abs_le_sqrt
    (F := FiniteField.Extension k p (2 * s)) (p := p) (μ := m * s) (f := g)
    hp2 hdegE hcardE' he
  -- Bombieri 的仿射点数即 `aeval` 计数
  have haff : affCount g
      = (univ.filter (fun pt : FiniteField.Extension k p (2 * s) ×
          FiniteField.Extension k p (2 * s) => pt.2 ^ 2 = aeval pt.1 f)).card := by
    unfold affCount
    simp only [hg, Polynomial.eval_map_algebraMap]
  set N : ℕ := (univ.filter (fun pt : FiniteField.Extension k p (2 * s) ×
    FiniteField.Extension k p (2 * s) => pt.2 ^ 2 = aeval pt.1 f)).card with hNdef
  have hNaff := Naff_aeval_sub_card_eq_BQ (k := k)
    (K := FiniteField.Extension k p (2 * s)) (f := f) (j := 2 * s)
    (by omega) (by rw [ringChar.eq (R := k) p]; exact hp2) hcardE
  have hN' : (((N : ℤ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℤ) : ℤ) : ℂ)
      = BQ (chiResC f) (2 * s) := hNaff
  have hreal : |(N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)|
      ≤ 3 * Real.sqrt (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ) := by
    rw [← haff]
    exact hb
  have hnormeq : ‖BQ (chiResC f) (2 * s)‖
      = |(N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)| := by
    rw [← hN']
    have hcast : (((N : ℤ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℤ) : ℤ) : ℂ)
        = (((N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hsqrt : Real.sqrt (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)
      = (Fintype.card k : ℝ) ^ s := by
    rw [hcardE, Nat.cast_pow, show 2 * s = s * 2 from by ring, pow_mul,
      Real.sqrt_sq (by positivity)]
  calc ‖BQ (chiResC f) (2 * s)‖
      = |(N : ℝ) - (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ)| := hnormeq
    _ ≤ 3 * Real.sqrt (Fintype.card (FiniteField.Extension k p (2 * s)) : ℝ) := hreal
    _ = 3 * (Fintype.card k : ℝ) ^ s := by rw [hsqrt]

/-- **偶数层的 Bombieri 界**（`#k ≥ 5` 的充分形式）：
`#k = p^m`、`p ≠ 2`、`#k ≥ 5`、`deg f = 3` 时，对每个 `s ≥ 1`，
`‖BQ (chiResC f) (2s)‖ ≤ 3 (#k)^s`。 -/
theorem BQ_two_mul_le_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hdeg : f.natDegree = 3) (s : ℕ) (hs : 1 ≤ s) :
    ‖BQ (chiResC f) (2 * s)‖ ≤ 3 * (Fintype.card k : ℝ) ^ s := by
  refine BQ_two_mul_le_of_bombieri_pow hp2 hcardk hdeg s hs ?_
  have hqle : Fintype.card k ≤ Fintype.card k ^ s := by
    have h := pow_le_pow_right' (by omega : 1 ≤ Fintype.card k) hs
    simpa using h
  calc 5 ≤ Fintype.card k := hq5
    _ ≤ Fintype.card k ^ s := hqle
    _ = p ^ (m * s) := by rw [hcardk, pow_mul]

end EvenLayer

/-! ## 偶数层幂和的增长引理 -/

section EvenGrowth

/-- **偶数幂和增长引理**：若 `αβ = q` 且偶数层幂和对 `s` 一致有界，
则 `‖α‖ = √q`。对 `α², β²` 用增长引理（基域大小 `q²`）。 -/
theorem norm_eq_sqrt_of_even_powerSum {q C : ℝ} {α β : ℂ}
    (hq : 0 < q) (hC : 0 ≤ C) (hαβ : α * β = (q : ℂ))
    (hbound : ∀ s : ℕ, 1 ≤ s → ‖α ^ (2 * s) + β ^ (2 * s)‖ ≤ C * q ^ s) :
    ‖α‖ = Real.sqrt q := by
  set A : ℂ := α ^ 2 with hA
  set B : ℂ := β ^ 2 with hB
  have hq2 : 0 < q ^ 2 := by positivity
  have hprod : A * B = ((q ^ 2 : ℝ) : ℂ) := by
    rw [hA, hB, ← mul_pow, hαβ]
    push_cast
    ring
  have hbound' : ∀ r : ℕ, 1 ≤ r → ‖A ^ r + B ^ r‖ ≤ C * (Real.sqrt (q ^ 2)) ^ r := by
    intro r hr
    rw [Real.sqrt_sq hq.le, hA, hB, ← pow_mul, ← pow_mul]
    exact hbound r hr
  have hA_norm : ‖A‖ = Real.sqrt (q ^ 2) :=
    norm_eq_sqrt_of_uniform_powerSum hq2 hC hprod hbound'
  have hsq : ‖α‖ ^ 2 = q := by
    have h := hA_norm
    rw [hA, norm_pow] at h
    rwa [Real.sqrt_sq hq.le] at h
  rw [← Real.sqrt_sq (norm_nonneg α), hsq]

/-- **偶数层一致界 ⇒ 二次 L 多项式根模长**：
`1 + a u + q u² = (1 - αu)(1 - βu)`（`α+β = -a`、`αβ = q`），
若偶数层幂和一致有界，则每个复零点满足 `‖u‖² = q⁻¹`。 -/
theorem quadratic_root_normSq_of_even_powerSum {q C : ℝ} {a α β : ℂ}
    (hq : 0 < q) (hC : 0 ≤ C)
    (hαβ : α * β = (q : ℂ)) (hsum : α + β = -a)
    (hbound : ∀ s : ℕ, 1 ≤ s → ‖α ^ (2 * s) + β ^ (2 * s)‖ ≤ C * q ^ s) :
    ∀ u : ℂ, 1 + a * u + (q : ℂ) * u ^ 2 = 0 → ‖u‖ ^ 2 = (q : ℝ)⁻¹ := by
  have hαnorm : ‖α‖ = Real.sqrt q :=
    norm_eq_sqrt_of_even_powerSum hq hC hαβ hbound
  have hβnorm : ‖β‖ = Real.sqrt q :=
    norm_eq_sqrt_of_even_powerSum hq hC (by rw [mul_comm]; exact hαβ)
      (fun s hs => by rw [add_comm]; exact hbound s hs)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hαβ
    exact hq.ne' (Complex.ofReal_eq_zero.mp hαβ.symm)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hαβ
    exact hq.ne' (Complex.ofReal_eq_zero.mp hαβ.symm)
  intro u hu
  have hfac : (1 - α * u) * (1 - β * u) = 1 + a * u + (q : ℂ) * u ^ 2 := by
    have ha : a = -(α + β) := by
      rw [hsum, neg_neg]
    rw [ha, ← hαβ]
    ring
  rw [← hfac] at hu
  rcases mul_eq_zero.mp hu with h | h
  · have huα : u = α⁻¹ := by
      have h1 : α * u = 1 := (sub_eq_zero.mp h).symm
      exact eq_inv_of_mul_eq_one_right h1
    rw [huα, norm_inv, hαnorm, inv_pow, Real.sq_sqrt hq.le]
  · have huβ : u = β⁻¹ := by
      have h1 : β * u = 1 := (sub_eq_zero.mp h).symm
      exact eq_inv_of_mul_eq_one_right h1
    rw [huβ, norm_inv, hβnorm, inv_pow, Real.sq_sqrt hq.le]

/-- **根模长 ⇒ 临界线**：若 `‖u‖² = q⁻¹` 且 `u = q^{-s}`，则 `Re s = 1/2`。 -/
theorem critical_line_of_root_normSq {q : ℝ} (hq : 1 < q) {u s : ℂ}
    (hu : ‖u‖ ^ 2 = (q : ℝ)⁻¹) (hs : u = (q : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  have hq1 : (q : ℝ) ≠ 1 := ne_of_gt hq
  have hsq : ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (q : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq0)]
    norm_num
    rw [Real.rpow_neg_one]
  have hnorm : ‖u‖ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h2 : ‖u‖ ^ 2 = ((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
      rw [hu, hsq]
    calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg u)).symm
      _ = Real.sqrt (((q : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) := by rw [h2]
      _ = (q : ℝ) ^ (-(1 / 2 : ℝ)) := Real.sqrt_sq (Real.rpow_nonneg hq0.le _)
  have hexp : ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) :=
    Complex.norm_cpow_eq_rpow_re_of_pos hq0 (-s)
  have hkey : (q : ℝ) ^ (-s.re) = (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← hexp, ← hs, hnorm]
  have hExp := (Real.rpow_right_inj hq0 hq1).mp hkey
  linarith

end EvenGrowth

/-! ## 阈值形式：小域 `q=3` 只需从第 `S` 层起有界 -/

section Eventual

/-- **最终一致的幂和增长引理**：只需对 `r ≥ S` 有界，结论不变。 -/
theorem norm_eq_sqrt_of_eventual_powerSum {α β : ℂ} {q C : ℝ} {S : ℕ}
    (hq : 0 < q) (hC : 0 ≤ C) (hprod : α * β = (q : ℂ))
    (hbound : ∀ r : ℕ, S ≤ r → ‖α ^ r + β ^ r‖ ≤ C * (Real.sqrt q) ^ r) :
    ‖α‖ = Real.sqrt q := by
  have hq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hprod
    exact hq.ne' (Complex.ofReal_eq_zero.mp hprod.symm)
  have hnorm_prod : ‖α‖ * ‖β‖ = q := by
    rw [← norm_mul, hprod, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
  have key : ∀ {γ δ : ℂ}, γ * δ = (q : ℂ) →
      (∀ r : ℕ, S ≤ r → ‖γ ^ r + δ ^ r‖ ≤ C * (Real.sqrt q) ^ r) →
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
    set r' : ℕ := max r S with hr'def
    have hr'r : r ≤ r' := le_max_left _ _
    have hr'S : S ≤ r' := le_max_right _ _
    have hr' : C + 1 < x ^ r' := by
      have hmono : x ^ r ≤ x ^ r' := pow_le_pow_right₀ hratio.le hr'r
      linarith
    have hxr1 : (1 : ℝ) ≤ x ^ r' := one_le_pow₀ hratio.le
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
    have hγr : ‖γ‖ ^ r' = x ^ r' * (Real.sqrt q) ^ r' := by
      rw [hγ_eq, mul_pow]
    have hδr : ‖δ‖ ^ r' = (Real.sqrt q) ^ r' / x ^ r' := by
      rw [hδ_eq, div_pow]
    have hlow : ‖γ ^ r' + δ ^ r'‖ ≥ ‖γ‖ ^ r' - ‖δ‖ ^ r' := by
      have h := norm_add_le (γ ^ r' + δ ^ r') (-(δ ^ r'))
      rw [add_neg_cancel_right, norm_neg, norm_pow, norm_pow] at h
      linarith
    have hpos : 0 < (Real.sqrt q) ^ r' := pow_pos hq0 r'
    have hgt : C * (Real.sqrt q) ^ r' < ‖γ ^ r' + δ ^ r'‖ := by
      have hCx : C < x ^ r' - 1 := by linarith
      have h1 : C * (Real.sqrt q) ^ r' < (x ^ r' - 1) * (Real.sqrt q) ^ r' :=
        mul_lt_mul_of_pos_right hCx hpos
      have h2 : (x ^ r' - 1) * (Real.sqrt q) ^ r' ≤ ‖γ‖ ^ r' - ‖δ‖ ^ r' := by
        rw [hγr, hδr]
        have hxrpos : 0 < x ^ r' := pow_pos hxpos r'
        have hle : (Real.sqrt q) ^ r' / x ^ r' ≤ (Real.sqrt q) ^ r' := by
          rw [div_le_iff₀ hxrpos]
          nlinarith [hpos, hxr1]
        nlinarith
      linarith
    linarith [hboundγ r' hr'S]
  rcases lt_trichotomy (‖α‖ / Real.sqrt q) 1 with hlt | heq | hgt
  · have hβnorm : ‖β‖ = q / ‖α‖ := by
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
    have hbound' : ∀ r : ℕ, S ≤ r → ‖β ^ r + α ^ r‖ ≤ C * (Real.sqrt q) ^ r := by
      intro r hr
      rw [add_comm]
      exact hbound r hr
    exact False.elim (key hprod' hbound' hβratio)
  · exact (div_eq_one_iff_eq hq0.ne').mp heq
  · exact False.elim (key hprod hbound hgt)

/-- **偶数层阈值增长引理**：对 `s ≥ S` 的偶数层幂和有界即可。 -/
theorem norm_eq_sqrt_of_eventual_even_powerSum {q C : ℝ} {α β : ℂ} {S : ℕ}
    (hq : 0 < q) (hC : 0 ≤ C) (hαβ : α * β = (q : ℂ))
    (hbound : ∀ s : ℕ, S ≤ s → ‖α ^ (2 * s) + β ^ (2 * s)‖ ≤ C * q ^ s) :
    ‖α‖ = Real.sqrt q := by
  set A : ℂ := α ^ 2 with hA
  set B : ℂ := β ^ 2 with hB
  have hq2 : 0 < q ^ 2 := by positivity
  have hprod : A * B = ((q ^ 2 : ℝ) : ℂ) := by
    rw [hA, hB, ← mul_pow, hαβ]
    push_cast
    ring
  have hbound' : ∀ r : ℕ, S ≤ r → ‖A ^ r + B ^ r‖ ≤ C * (Real.sqrt (q ^ 2)) ^ r := by
    intro r hr
    rw [Real.sqrt_sq hq.le, hA, hB, ← pow_mul, ← pow_mul]
    exact hbound r hr
  have hA_norm : ‖A‖ = Real.sqrt (q ^ 2) :=
    norm_eq_sqrt_of_eventual_powerSum hq2 hC hprod hbound'
  have hsq : ‖α‖ ^ 2 = q := by
    have h := hA_norm
    rw [hA, norm_pow] at h
    rwa [Real.sqrt_sq hq.le] at h
  rw [← Real.sqrt_sq (norm_nonneg α), hsq]

/-- **偶数层阈值界 ⇒ 二次 L 多项式根模长**。 -/
theorem quadratic_root_normSq_of_eventual_even_powerSum {q C : ℝ} {a α β : ℂ} {S : ℕ}
    (hq : 0 < q) (hC : 0 ≤ C)
    (hαβ : α * β = (q : ℂ)) (hsum : α + β = -a)
    (hbound : ∀ s : ℕ, S ≤ s → ‖α ^ (2 * s) + β ^ (2 * s)‖ ≤ C * q ^ s) :
    ∀ u : ℂ, 1 + a * u + (q : ℂ) * u ^ 2 = 0 → ‖u‖ ^ 2 = (q : ℝ)⁻¹ := by
  have hαnorm : ‖α‖ = Real.sqrt q :=
    norm_eq_sqrt_of_eventual_even_powerSum hq hC hαβ hbound
  have hβnorm : ‖β‖ = Real.sqrt q :=
    norm_eq_sqrt_of_eventual_even_powerSum hq hC (by rw [mul_comm]; exact hαβ)
      (fun s hs => by rw [add_comm]; exact hbound s hs)
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hαβ
    exact hq.ne' (Complex.ofReal_eq_zero.mp hαβ.symm)
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hαβ
    exact hq.ne' (Complex.ofReal_eq_zero.mp hαβ.symm)
  intro u hu
  have hfac : (1 - α * u) * (1 - β * u) = 1 + a * u + (q : ℂ) * u ^ 2 := by
    have ha : a = -(α + β) := by
      rw [hsum, neg_neg]
    rw [ha, ← hαβ]
    ring
  rw [← hfac] at hu
  rcases mul_eq_zero.mp hu with h | h
  · have huα : u = α⁻¹ := by
      have h1 : α * u = 1 := (sub_eq_zero.mp h).symm
      exact eq_inv_of_mul_eq_one_right h1
    rw [huα, norm_inv, hαnorm, inv_pow, Real.sq_sqrt hq.le]
  · have huβ : u = β⁻¹ := by
      have h1 : β * u = 1 := (sub_eq_zero.mp h).symm
      exact eq_inv_of_mul_eq_one_right h1
    rw [huβ, norm_inv, hβnorm, inv_pow, Real.sq_sqrt hq.le]

end Eventual

/-! ## 逆根存在性 -/

/-- **逆根存在性**：任意 `a, q : ℂ` 存在 `α, β` 使 `αβ = q`、`α+β = -a`。 -/
theorem exists_reciprocal_roots (a q : ℂ) : ∃ α β : ℂ, α * β = q ∧ α + β = -a := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 4 * q) (by norm_num : 0 < 2)
  refine ⟨(-a + w) / 2, (-a - w) / 2, ?_, ?_⟩
  · have hw2 : w ^ 2 = a ^ 2 - 4 * q := hw
    field_simp
    linear_combination -hw2
  · ring

/-! ## 一般三次曲线：`A_2 = q` 时的组装 -/

section Application

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]
variable {p m : ℕ} [Fact p.Prime] [CharP k p]

/-- **一般三次曲线的尖锐根模长**（`A_2 = q`）：
若 `#k = p^m`、`p ≠ 2`、`#k ≥ 5`、`f` 首一三次且 `A_2 = q`，
则 `L(u)=1+A_1u+qu²` 的每个复零点满足 `‖u‖²=q⁻¹`。 -/
theorem Lmixed_root_normSq_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {α β : ℂ} (hαβ : α * β = (Fintype.card k : ℂ))
    (hsum : α + β = -(AQ (chiResC f) 1))
    {u : ℂ} (hu : LmixedPoly f u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  have hbound : ∀ s : ℕ, 1 ≤ s →
      ‖α ^ (2 * s) + β ^ (2 * s)‖ ≤ 3 * (Fintype.card k : ℝ) ^ s := by
    intro s hs
    have h := BQ_two_mul_le_of_bombieri (p := p) (m := m) (f := f) hp2 hcardk hq5 hdeg s hs
    rw [BQ_eq_neg_powerSum hf hdeg h2 hk hαβ hsum (2 * s) (by omega), norm_neg] at h
    exact h
  have hqcast : (((Fintype.card k : ℝ)) : ℂ) = (Fintype.card k : ℂ) := by
    push_cast
    ring
  have hu' : 1 + AQ (chiResC f) 1 * u + (((Fintype.card k : ℝ)) : ℂ) * u ^ 2 = 0 := by
    rw [hqcast]
    exact hu
  exact quadratic_root_normSq_of_even_powerSum (q := (Fintype.card k : ℝ)) (C := 3)
    (a := AQ (chiResC f) 1) (α := α) (β := β) hq (by norm_num) hαβ hsum hbound u hu'

/-- **一般三次曲线的临界线**（`A_2 = q`）：若 `u = q^{-s}` 是
`L(u)=1+A_1u+qu²` 的零点，则 `Re s = 1/2`。 -/
theorem Lmixed_critical_line_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {α β : ℂ} (hαβ : α * β = (Fintype.card k : ℂ))
    (hsum : α + β = -(AQ (chiResC f) 1))
    {u s : ℂ} (hu : LmixedPoly f u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq1 : (1 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hroot := Lmixed_root_normSq_of_bombieri (p := p) (m := m) hp2 hcardk hq5 hf hdeg h2 hk
    hαβ hsum hu
  have hqcast : (((Fintype.card k : ℝ)) : ℂ) = (Fintype.card k : ℂ) := by
    push_cast
    ring
  have hs' : u = (((Fintype.card k : ℝ)) : ℂ) ^ (-s) := by
    rw [hs, hqcast]
  exact critical_line_of_root_normSq hq1 hroot hs'

/-- **阈值版尖锐根模长**：只需从第 `S` 层起 Bombieri 可用（`5 ≤ p^(m*S)`），
逆根由 `exists_reciprocal_roots` 构造。 -/
theorem Lmixed_root_normSq_of_eventual_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {S : ℕ} (hS : 1 ≤ S) (he5 : 5 ≤ p ^ (m * S))
    {u : ℂ} (hu : LmixedPoly f u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have hq : (0 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨α, β, hαβ, hsum⟩ :=
    exists_reciprocal_roots (AQ (chiResC f) 1) (Fintype.card k : ℂ)
  have hbound : ∀ s : ℕ, S ≤ s →
      ‖α ^ (2 * s) + β ^ (2 * s)‖ ≤ 3 * (Fintype.card k : ℝ) ^ s := by
    intro s hs
    have hs1 : 1 ≤ s := le_trans hS hs
    have he : 5 ≤ p ^ (m * s) := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
      exact le_trans he5 (pow_le_pow_right' hp1 (Nat.mul_le_mul_left m hs))
    have h := BQ_two_mul_le_of_bombieri_pow (p := p) (m := m) (f := f) hp2 hcardk hdeg s hs1 he
    rw [BQ_eq_neg_powerSum hf hdeg h2 hk hαβ hsum (2 * s) (by omega), norm_neg] at h
    exact h
  have hqcast : (((Fintype.card k : ℝ)) : ℂ) = (Fintype.card k : ℂ) := by
    push_cast
    ring
  have hu' : 1 + AQ (chiResC f) 1 * u + (((Fintype.card k : ℝ)) : ℂ) * u ^ 2 = 0 := by
    rw [hqcast]
    exact hu
  exact quadratic_root_normSq_of_eventual_even_powerSum (q := (Fintype.card k : ℝ)) (C := 3)
    (a := AQ (chiResC f) 1) (α := α) (β := β) (S := S) hq (by norm_num) hαβ hsum hbound u hu'

/-- **阈值版临界线**。 -/
theorem Lmixed_critical_line_of_eventual_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {S : ℕ} (hS : 1 ≤ S) (he5 : 5 ≤ p ^ (m * S))
    {u s : ℂ} (hu : LmixedPoly f u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have hq1 : (1 : ℝ) < (Fintype.card k : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hroot := Lmixed_root_normSq_of_eventual_bombieri (p := p) (m := m) hp2 hcardk
    hf hdeg h2 hk hS he5 hu
  have hqcast : (((Fintype.card k : ℝ)) : ℂ) = (Fintype.card k : ℂ) := by
    push_cast
    ring
  have hs' : u = (((Fintype.card k : ℝ)) : ℂ) ^ (-s) := by
    rw [hs, hqcast]
  exact critical_line_of_root_normSq hq1 hroot hs'

/-- **奇特征任意基域（`#k ≥ 3`）的尖锐根模长**：取阈值 `S = 2`，
`p^(m*2) = (#k)² ≥ 9 ≥ 5`，故 `q = 3` 也被覆盖。 -/
theorem Lmixed_root_normSq_of_bombieri_odd {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {u : ℂ} (hu : LmixedPoly f u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  have heq : p ^ (m * 2) = Fintype.card k ^ 2 := by
    rw [pow_mul, hcardk]
  have he5 : 5 ≤ p ^ (m * 2) := by
    rw [heq]
    nlinarith
  exact Lmixed_root_normSq_of_eventual_bombieri (p := p) (m := m) hp2 hcardk hf hdeg h2 hk
    (S := 2) (by norm_num) he5 hu

/-- **奇特征任意基域（`#k ≥ 3`）的临界线**。 -/
theorem Lmixed_critical_line_of_bombieri_odd {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq3 : 3 ≤ Fintype.card k)
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    (h2 : AQ (chiResC f) 2 = (Fintype.card k : ℂ)) (hk : ringChar k ≠ 2)
    {u s : ℂ} (hu : LmixedPoly f u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 := by
  have heq : p ^ (m * 2) = Fintype.card k ^ 2 := by
    rw [pow_mul, hcardk]
  have he5 : 5 ≤ p ^ (m * 2) := by
    rw [heq]
    nlinarith
  exact Lmixed_critical_line_of_eventual_bombieri (p := p) (m := m) hp2 hcardk hf hdeg h2 hk
    (S := 2) (by norm_num) he5 hu hs

end Application

end FormalDerivativeRiemann
