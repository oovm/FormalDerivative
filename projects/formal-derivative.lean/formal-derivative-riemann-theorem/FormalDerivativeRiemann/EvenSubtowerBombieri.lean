import FormalDerivativeRiemann.EvenDegreeInversion
import FormalDerivativeRiemann.GeneralCubicEuler
import FormalDerivativeRiemann.EvenWitnessExist

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次模的子塔偶数层 Bombieri 界（逻辑块 C）

设 `D ∈ F[X]` 首一、平方自由、`deg D = 2g+2`（`g ≥ 1`），`p ≠ 2`。
取 `D` 的首一不可约因子 `P`（`r = deg P`）。对每个 `s ≥ 1` 满足
`2g+2 ≤ q^{rs}`，在子塔层 `L = F_{q^{2rs}}` 上：

* `P` 在 `L` 中有根 `a`（`r ∣ 2rs`，`X^{#L} − X` 在 `L` 上分裂）；
* 倒数平移 `H = invTrans D a` 满足 `deg H = 2g+1`（奇数次）；
* 点数恒等式 `affCount H = affCount D + 1`；
* 奇数次 Bombieri 界（`affCount_abs_le_sqrt_gen`，不需要首一）给
  `|affCount H − #L| ≤ (3g+2)·q^{rs}`。

合成：`‖BQ (chiResC D) (2rs)‖ ≤ (3g+2)·q^{rs} + 1`
（Euler 桥 `Naff_aeval_sub_card_eq_BQ` 无次数限制，`BQ = N_aff(D) − #L`）。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p m : ℕ} [Fact p.Prime] [CharP F p]

/-- **子塔偶数层 Bombieri 界**：偶数次 `deg D = 2g+2` 的首一平方自由模，
在含 `D` 的不可约因子之根的平方大小扩域层上，`BQ` 有奇数次形式的界（多 `+1`）。 -/
theorem BQ_two_mul_le_of_bombieri_even {D : F[X]} {d g r : ℕ} (hp2 : p ≠ 2)
    (hD : D.Monic) (hd : D.natDegree = d) (hdg : d = 2 * g + 2) (hsf : Squarefree D)
    (hcardF : Fintype.card F = p ^ m)
    (P : F[X]) (hPm : P.Monic) (hPi : Irreducible P) (hPd : P ∣ D)
    (hr : P.natDegree = r) (hr1 : 1 ≤ r)
    (s : ℕ) (hs : 1 ≤ s) (he : 2 * g + 2 ≤ Fintype.card F ^ (r * s)) :
    ‖BQ (chiResC D) (2 * r * s)‖
      ≤ (3 * g + 2) * (Fintype.card F : ℝ) ^ (r * s) + 1 := by
  classical
  -- ## 1. 子塔层 L = F_{q^{2rs}}
  set n : ℕ := 2 * r * s with hn
  have hn1 : 1 ≤ n := by
    have h1 : 1 ≤ r * s := Nat.mul_le_mul hr1 hs
    have h2 : r * s ≤ 2 * (r * s) := by nlinarith
    calc 1 ≤ r * s := h1
      _ ≤ 2 * (r * s) := h2
      _ = 2 * r * s := by ring
  haveI : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn1⟩
  set L := FiniteField.Extension F p n with hLdef
  haveI : Fintype L := Fintype.ofFinite _
  haveI : DecidableEq L := Classical.decEq _
  haveI : CharP L p :=
    (Algebra.charP_iff (ZMod p) L p).mp (ZMod.charP p)
  have hcardL : Fintype.card L = Fintype.card F ^ n := by
    rw [Fintype.card_eq_nat_card,
      FiniteField.natCard_extension (k := F) (p := p) (n := n),
      ← Nat.card_eq_fintype_card]
  have hcardL' : Fintype.card L = p ^ (2 * (m * r * s)) := by
    rw [hcardL, hcardF, ← pow_mul]
    push_cast
    ring
  have hsqrt : Real.sqrt (Fintype.card L : ℝ) = (Fintype.card F : ℝ) ^ (r * s) := by
    rw [hcardL, Nat.cast_pow]
    have h2 : (n : ℕ) = r * s * 2 := by
      rw [hn]
      ring
    rw [h2, pow_mul, Real.sqrt_sq (by positivity)]
  -- ## 2. P 在 L 中有根
  have rdvd : r ∣ n := ⟨2 * s, by rw [hn]; ring⟩
  have hXpow : P ∣ (X ^ (Nat.card F) ^ n - X : F[X]) := by
    rw [← hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X]
    rw [hr]
    exact rdvd
  have hPne : P.map (algebraMap F L) ≠ 0 := (hPm.map (algebraMap F L)).ne_zero
  have hmapdvd : P.map (algebraMap F L) ∣
      (X ^ Nat.card L - X : L[X]) := by
    have hmap : (X ^ (Nat.card F) ^ n - X : F[X]).map (algebraMap F L)
        = (X ^ Nat.card L - X : L[X]) := by
      rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        show (Nat.card F : ℕ) ^ n = Nat.card L from by
          rw [Nat.card_eq_fintype_card, ← hcardL, Nat.card_eq_fintype_card]]
    have h := map_dvd (algebraMap F L) hXpow
    rw [hmap] at h
    exact h
  have hXne : (X ^ Nat.card L - X : L[X]) ≠ 0 :=
    Polynomial.X_pow_sub_X_ne_zero (by
      have hq : 1 < Fintype.card F := Fintype.one_lt_card
      have h1 : 1 < Nat.card L := by
        rw [Nat.card_eq_fintype_card, hcardL]
        exact Nat.one_lt_pow (by omega : n ≠ 0) hq
      exact h1)
  have hsplitsP : Splits (P.map (algebraMap F L)) :=
    (Polynomial.splits_X_pow_nat_card_sub_X (K := L)).of_dvd hXne hmapdvd
  have hdegP : degree (P.map (algebraMap F L)) ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hPne]
    rw [Polynomial.natDegree_map, hr]
    intro hc
    have hc2 : r = 0 := WithBot.coe_injective hc
    omega
  obtain ⟨a, ha⟩ := hsplitsP.exists_eval_eq_zero hdegP
  -- ## 3. 倒数平移 H 与点数恒等式
  set DM : L[X] := D.map (algebraMap F L) with hDMdef
  have hDMmonic : DM.Monic := hD.map (algebraMap F L)
  have hDMdeg : DM.natDegree = d := by
    rw [hDMdef, Polynomial.natDegree_map]
    exact hd
  have hDMroot : DM.eval a = 0 := by
    obtain ⟨Q, hQ⟩ := hPd
    rw [hDMdef, hQ, Polynomial.map_mul, Polynomial.eval_mul]
    rw [ha]
    simp
  have hL2 : (2 : L) ≠ 0 := by
    intro h
    have hdvd : (p : ℕ) ∣ 2 := by
      rw [← CharP.cast_eq_zero_iff L p 2]
      exact h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have hge : 2 ≤ p := (Fact.out (p := p.Prime)).two_le
    omega
  have hsimple : (DM.derivative).eval a ≠ 0 := by
    rw [hDMdef, Polynomial.derivative_map]
    have h : D.eval₂ (algebraMap F L) a = 0 := by
      rw [Polynomial.eval₂_eq_eval_map]
      exact hDMroot
    have h2 : (D.derivative).eval₂ (algebraMap F L) a ≠ 0 :=
      derivative_ne_zero_of_root_of_squarefree (L := L) hsf h
    rw [← Polynomial.eval₂_eq_eval_map]
    exact h2
  set H : L[X] := invTrans DM a with hHdef
  have hHdeg : H.natDegree = 2 * g + 1 := by
    rw [hHdef]
    have h := natDegree_invTrans hDMdeg (by omega) hDMroot hsimple
    rw [h]
    omega
  have hDMdeg2 : DM.natDegree = 2 * g + 2 := by
    rw [hDMdeg, hdg]
  have hcount : affCount H = affCount DM + 1 := by
    rw [hHdef]
    refine affCount_invTrans (g := g) hL2 hDMmonic hDMdeg2 hDMroot hsimple
  -- ## 4. 奇数次 Bombieri 界（H 上）
  have hhe : 2 * g + 2 ≤ p ^ (m * r * s) := by
    have hq : Fintype.card F ^ (r * s) = p ^ (m * r * s) := by
      rw [hcardF, ← pow_mul]
      congr 1
      ring
    exact le_trans he (by rw [← hq])
  have hb := CFunc.affCount_abs_le_sqrt_gen (F := L) (p := p) (μ := m * r * s)
    (f := H) (d := 2 * g + 1) (g := g) hp2 hHdeg (by omega) hcardL' hhe
  -- ## 5. Euler 桥与合成
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq (R := F) p]
    exact hp2
  have hNaff : ((((univ.filter (fun p : L × L => p.2 ^ 2 = aeval p.1 D)).card : ℤ)
      - Fintype.card L : ℤ) : ℂ) = BQ (chiResC D) n :=
    Naff_aeval_sub_card_eq_BQ (k := F) (K := L) D n hn1 hk hcardL
  have hfeq : (univ.filter (fun p : L × L => p.2 ^ 2 = aeval p.1 D)).card = affCount DM := by
    unfold affCount
    refine congrArg Finset.card ?_
    refine Finset.filter_congr ?_
    intro pt _
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have heq : (BQ (chiResC D) n : ℂ)
      = ((affCount DM : ℝ) - (Fintype.card L : ℝ) : ℂ) := by
    rw [← hNaff, hfeq]
    push_cast
    rfl
  have hBQreal : ‖BQ (chiResC D) n‖
      = |(affCount DM : ℝ) - (Fintype.card L : ℝ)| := by
    rw [heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hshift : (affCount DM : ℝ) = (affCount H : ℝ) - 1 := by
    rw [hcount]
    push_cast
    ring
  calc ‖BQ (chiResC D) (2 * r * s)‖
      = ‖BQ (chiResC D) n‖ := by rw [show (2 : ℕ) * r * s = n from rfl]
    _ = |(affCount DM : ℝ) - (Fintype.card L : ℝ)| := hBQreal
    _ = |(affCount H : ℝ) - 1 - (Fintype.card L : ℝ)| := by rw [hshift]
    _ ≤ |(affCount H : ℝ) - (Fintype.card L : ℝ)| + |(1 : ℝ)| := by
        have h1 : (affCount H : ℝ) - 1 - (Fintype.card L : ℝ)
            = (affCount H : ℝ) - ((Fintype.card L : ℝ) + 1) := by ring
        rw [h1]
        have h := abs_sub_le ((affCount H : ℝ))
          ((Fintype.card L : ℝ)) ((Fintype.card L : ℝ) + 1)
        have h2 : (Fintype.card L : ℝ) - ((Fintype.card L : ℝ) + 1) = -(1 : ℝ) := by ring
        rw [h2, abs_neg, abs_one] at h
        rw [abs_one]
        exact h
    _ ≤ (3 * g + 2) * Real.sqrt (Fintype.card L : ℝ) + 1 := by
        rw [abs_one]
        linarith
    _ = (3 * g + 2) * (Fintype.card F : ℝ) ^ (r * s) + 1 := by rw [hsqrt]

end FormalDerivativeRiemann
