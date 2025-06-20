import FormalDerivativeRiemann.BombieriAux
import FormalDerivativeRiemann.GeneralCubicEuler
import FormalDerivativeRiemann.GeneralCubicMixedClosed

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

/-- **偶数层的 Bombieri 界**：`#k = p^m`、`p ≠ 2`、`#k ≥ 5`、`deg f = 3`
时，对每个 `s ≥ 1`，`‖BQ (chiResC f) (2s)‖ ≤ 3 (#k)^s`。 -/
theorem BQ_two_mul_le_of_bombieri {f : k[X]} (hp2 : p ≠ 2)
    (hcardk : Fintype.card k = p ^ m) (hq5 : 5 ≤ Fintype.card k)
    (hdeg : f.natDegree = 3) (s : ℕ) (hs : 1 ≤ s) :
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
  -- `p^(m*s) = q^s ≥ q ≥ 5`
  have he : 5 ≤ p ^ (m * s) := by
    have hqle : Fintype.card k ≤ Fintype.card k ^ s := by
      have h := pow_le_pow_right' (by omega : 1 ≤ Fintype.card k) hs
      simpa using h
    calc 5 ≤ Fintype.card k := hq5
      _ ≤ Fintype.card k ^ s := hqle
      _ = p ^ (m * s) := by rw [hcardk, pow_mul]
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

end Application

end FormalDerivativeRiemann
