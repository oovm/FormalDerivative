import FormalDerivativeRiemann.EvenWitness
import FormalDerivativeRiemann.EvenWitnessExist

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次模：见证元的存在性

`T = Σ_{deg r < d} η(res(r, D)) = 0` 的最后一环是**见证元**
`u`（与 `D` 互素、`η(res(u, D)) = −1`）的存在性。本文件完成构造：

* `resultant_mul_right_nat`：`res(f, g·h) = res(f, g)·res(f, h)`（自然次数参数）；
* `exists_witness_etaQ`：`D` 首一、平方自由、`deg D = d` 为正偶数时，存在首一 `d` 次
  多项式 `u`，与 `D` 互素且 `η(res(u, D)) = −1`。

构造：取 `D` 的首一不可约因子 `P`，`Q := D / P`；平方自由给出 `IsCoprime P Q`。
`K = F[x]/(P)` 是有限域，`quadraticChar_exists_neg_one` 给出类 `y ∈ K` 使
`η_K(y) = −1`；把 `y` 写成首一 `deg P` 次多项式 `f` 的取值，得到 `η(res(P, f)) = −1`。
中国剩余拼出 `u₀ ≡ f (mod P)`、`u₀ ≡ 1 (mod Q)`，再提升为次数恰为 `d` 的首一多项式 `u`。
`d` 偶给出（自然次数参数下 `res` 交换两个变量无符号）

`res(u, D) = res(u, P)·res(u, Q) = res(P, u)·1 = res(P, f)`，

同余类不变性使中间一步成立，故 `η(res(u, D)) = η(res(P, f)) = −1`。
-/

namespace FormalDerivativeRiemann

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 结式在第二个变量上的乘性（自然次数参数） -/

/-- `res(f, g·h) = res(f, g)·res(f, h)`。 -/
theorem resultant_mul_right_nat {f g h : F[X]} (hg : g ≠ 0) (hh : h ≠ 0) :
    Polynomial.resultant f (g * h) = Polynomial.resultant f g * Polynomial.resultant f h := by
  rw [show (g * h).natDegree = g.natDegree + h.natDegree from Polynomial.natDegree_mul hg hh]
  exact Polynomial.resultant_mul_right f g h f.natDegree le_rfl

/-! ## 见证元的存在性 -/

/-- **见证元存在**：`D` 首一、平方自由、`deg D = d` 为正偶数时，存在首一 `d` 次
多项式 `u`，与 `D` 互素且 `η(res(u, D)) = −1`。 -/
theorem exists_witness_etaQ {p : ℕ} [Fact p.Prime] [CharP F p] {D : F[X]} {d : ℕ}
    (hev : Even d) (hD : D.Monic) (hd : D.natDegree = d) (hd0 : 0 < d)
    (hsf : Squarefree D) (hk : ringChar F ≠ 2) :
    ∃ u : F[X], u.Monic ∧ IsCoprime u D ∧ etaQ (F := F) (Polynomial.resultant u D) = -1 := by
  classical
  -- ## 1. 分解 `D = P * Q`：`P` 首一不可约，`P` 与 `Q` 互素
  obtain ⟨P, hPm, hPirr, hPdvd⟩ := exists_monic_irreducible_dvd hD (by omega)
  obtain ⟨Q, hQ⟩ := hPdvd
  have hPdvd' : P ∣ D := ⟨Q, hQ⟩
  have hPpos : 0 < P.natDegree := by
    rcases Nat.eq_zero_or_pos P.natDegree with h | h
    · exact absurd (Polynomial.eq_one_of_monic_natDegree_zero hPm h) hPirr.ne_one
    · exact h
  have hPne0 : P ≠ 0 := hPm.ne_zero
  have hQne0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hD.ne_zero hQ
  have hQm : Q.Monic := hPm.of_mul_monic_left (hQ ▸ hD)
  have hPle : P.natDegree ≤ d := by
    have h := hPm.natDegree_le_of_dvd hD.ne_zero hPdvd'
    omega
  have hPnotdvd : ¬ P ∣ Q := by
    intro hPQ
    have hsq : P * P ∣ D := by
      rw [hQ]
      exact mul_dvd_mul_left P hPQ
    have hunit : IsUnit P := hsf P hsq
    rw [hPm.isUnit_iff.mp hunit, Polynomial.natDegree_one] at hPpos
    omega
  -- Bezout：`A * P + B * Q = 1`（在 `F[x]/(P)` 中把 `Q` 求逆）
  have hcop : IsCoprime P Q := by
    haveI : Fact (Irreducible P) := ⟨hPirr⟩
    have hQne : AdjoinRoot.mk P Q ≠ 0 := fun h => hPnotdvd (AdjoinRoot.mk_eq_zero.mp h)
    obtain ⟨t, ht⟩ := AdjoinRoot.mk_surjective ((AdjoinRoot.mk P Q)⁻¹)
    have hinv : AdjoinRoot.mk P (Q * t) = 1 := by
      rw [map_mul, ht, mul_inv_cancel₀ hQne]
    have hdvd : P ∣ Q * t - 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, hinv]
      simp
    obtain ⟨s, hs⟩ := hdvd
    have h1 : Q * t = 1 + P * s := by rw [← sub_eq_iff_eq_add']; exact hs
    refine ⟨-s, t, ?_⟩
    calc -s * P + t * Q = -(P * s) + Q * t := by ring
      _ = -(P * s) + (1 + P * s) := by rw [h1]
      _ = 1 := by ring
  -- ## 2. 首一 `deg P` 次见证多项式 `f`
  obtain ⟨f, hfm, hfdeg, hfchi⟩ := exists_monic_chiRes_eq_neg_one hPm hPirr hPpos hk
  -- ## 3. 中国剩余：`u₀ ≡ f (mod P)`、`u₀ ≡ 1 (mod Q)`
  obtain ⟨A, B, hAB⟩ := hcop
  set u₀ : F[X] := f + A * P * (1 - f) with hu₀
  have hPu₀ : P ∣ u₀ - f := ⟨A * (1 - f), by rw [hu₀]; ring⟩
  have hQu₀ : Q ∣ u₀ - 1 := by
    have h1 : A * P = 1 - B * Q := by rw [← hAB]; ring
    refine ⟨B * (f - 1), ?_⟩
    rw [hu₀]
    calc f + A * P * (1 - f) - 1 = (f - 1) * (1 - A * P) := by ring
      _ = (f - 1) * (B * Q) := by rw [h1]; ring
      _ = Q * (B * (f - 1)) := by ring
  -- ## 4. 提升为次数恰为 `d` 的首一多项式 `u`
  have hD1 : D ≠ 1 := by
    rintro rfl
    rw [Polynomial.natDegree_one] at hd
    omega
  set r₁ : F[X] := (u₀ - X ^ d) %ₘ D with hr₁def
  have hr₁deg : r₁.natDegree < d := by
    have h := Polynomial.natDegree_modByMonic_lt (u₀ - X ^ d) hD hD1
    rwa [hd] at h
  have hr₁deg' : r₁.degree < (d : WithBot ℕ) := by
    rcases eq_or_ne r₁ 0 with h0 | h0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr hr₁deg
  set u : F[X] := X ^ d + r₁ with hudef
  have hum : u.Monic := Polynomial.monic_X_pow_add hr₁deg'
  have hudeg : u.natDegree = d := by
    rw [hudef, Polynomial.natDegree_add_eq_left_of_degree_lt
      (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow]
  have hDdvd : D ∣ u - u₀ := by
    have h := Polynomial.dvd_modByMonic_sub (u₀ - X ^ d) D
    rw [← hr₁def] at h
    have heq : u - u₀ = r₁ - (u₀ - X ^ d) := by rw [hudef]; ring
    rw [heq]; exact h
  -- ## 5. 结式计算
  obtain ⟨t', ht'⟩ : ∃ t', u - f = P * t' := by
    have h1 : P ∣ u - u₀ := dvd_trans hPdvd' hDdvd
    have h2 : P ∣ (u - u₀) + (u₀ - f) := dvd_add h1 hPu₀
    have heq : (u - u₀) + (u₀ - f) = u - f := by ring
    rwa [heq] at h2
  obtain ⟨t, ht⟩ : ∃ t, u - 1 = Q * t := by
    have h1 : Q ∣ u - u₀ := dvd_trans (by rw [hQ]; exact dvd_mul_left Q P) hDdvd
    have h2 : Q ∣ (u - u₀) + (u₀ - 1) := dvd_add h1 hQu₀
    have heq : (u - u₀) + (u₀ - 1) = u - 1 := by ring
    rwa [heq] at h2
  -- 次数界：供模同余不变性使用
  have ht'deg : t'.natDegree + P.natDegree ≤ d := by
    rcases eq_or_ne t' 0 with h0 | h0
    · rw [h0, Polynomial.natDegree_zero, Nat.zero_add]; exact hPle
    · have hmul : (P * t').natDegree = P.natDegree + t'.natDegree :=
        Polynomial.natDegree_mul hPne0 h0
      have hle : (P * t').natDegree ≤ d := by
        rw [← ht']
        refine le_trans (Polynomial.natDegree_sub_le u f) (max_le ?_ ?_)
        · rw [hudeg]
        · rw [hfdeg]; exact hPle
      rw [hmul] at hle
      omega
  have htdeg : t.natDegree + Q.natDegree ≤ d := by
    rcases eq_or_ne t 0 with h0 | h0
    · exfalso
      rw [h0, mul_zero, sub_eq_zero] at ht
      rw [ht, Polynomial.natDegree_one] at hudeg
      omega
    · have h1 : (u - 1).natDegree = d := by
        have hlt : (-(1 : F[X])).degree < u.degree := by
          rw [Polynomial.degree_neg, Polynomial.degree_one,
            Polynomial.degree_eq_natDegree hum.ne_zero, hudeg]
          exact WithBot.coe_lt_coe.mpr hd0
        rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hudeg]
      have hmul : (Q * t).natDegree = Q.natDegree + t.natDegree :=
        Polynomial.natDegree_mul hQne0 h0
      rw [ht] at h1
      rw [hmul] at h1
      omega
  -- ### `res(u, Q) = 1`
  have hresQ : Polynomial.resultant u Q = 1 := by
    have hcomm : Polynomial.resultant u Q
        = (-1) ^ (u.natDegree * Q.natDegree) * Polynomial.resultant Q u :=
      Polynomial.resultant_comm (f := u) (g := Q) (m := u.natDegree) (n := Q.natDegree)
    have hsign : ((-1 : F) ^ (u.natDegree * Q.natDegree)) = 1 := by
      rw [hudeg]
      obtain ⟨k, hk⟩ := hev
      exact Even.neg_one_pow ⟨k * Q.natDegree, by rw [hk]; ring⟩
    have hQu1 : Polynomial.resultant Q u = 1 := by
      have hu1 : u = 1 + Q * t := by rw [← ht]; ring
      have hdeg1 : (1 + Q * t).natDegree = d := by rw [← hu1]; exact hudeg
      have hinv : Polynomial.resultant Q (1 + Q * t) Q.natDegree d
          = Polynomial.resultant Q 1 Q.natDegree d :=
        Polynomial.resultant_add_mul_right (f := Q) (g := (1 : F[X])) (p := t)
          (m := Q.natDegree) (n := d) htdeg le_rfl
      have hone : Polynomial.resultant Q 1 Q.natDegree d = 1 := by
        have hadd := Polynomial.resultant_add_right_deg (f := Q) (g := (1 : F[X]))
          (m := Q.natDegree) (n := 0) (k := d) (by simp)
        rw [Nat.zero_add] at hadd
        have h0 : Polynomial.resultant Q 1 Q.natDegree 0 = 1 := by
          rw [Polynomial.resultant_one_right, pow_zero]
        rw [hadd, h0, hQm.coeff_natDegree, one_pow, mul_one]
      rw [show Polynomial.resultant Q u = Polynomial.resultant Q (1 + Q * t) Q.natDegree d from by
        rw [hu1, hdeg1], hinv, hone]
    rw [hcomm, hsign, one_mul, hQu1]
  -- ### `res(u, P) = res(P, f)`
  have hresP : Polynomial.resultant u P = Polynomial.resultant P f := by
    have hcomm : Polynomial.resultant u P
        = (-1) ^ (u.natDegree * P.natDegree) * Polynomial.resultant P u :=
      Polynomial.resultant_comm (f := u) (g := P) (m := u.natDegree) (n := P.natDegree)
    have hsign : ((-1 : F) ^ (u.natDegree * P.natDegree)) = 1 := by
      rw [hudeg]
      obtain ⟨k, hk⟩ := hev
      exact Even.neg_one_pow ⟨k * P.natDegree, by rw [hk]; ring⟩
    have hPu : Polynomial.resultant P u = Polynomial.resultant P f := by
      have hu1 : u = f + P * t' := by rw [← ht']; ring
      have hdeg1 : (f + P * t').natDegree = d := by rw [← hu1]; exact hudeg
      have hinv : Polynomial.resultant P (f + P * t') P.natDegree d
          = Polynomial.resultant P f P.natDegree d :=
        Polynomial.resultant_add_mul_right (f := P) (g := f) (p := t')
          (m := P.natDegree) (n := d) ht'deg le_rfl
      have hnat : Polynomial.resultant P f P.natDegree d = Polynomial.resultant P f := by
        have hadd := Polynomial.resultant_add_right_deg (f := P) (g := f)
          (m := P.natDegree) (n := P.natDegree) (k := d - P.natDegree) (by rw [← hfdeg])
        have hsum : P.natDegree + (d - P.natDegree) = d := by omega
        rw [hsum] at hadd
        rw [hadd, hPm.coeff_natDegree, one_pow, one_mul, ← hfdeg]
      rw [show Polynomial.resultant P u = Polynomial.resultant P (f + P * t') P.natDegree d from by
        rw [hu1, hdeg1], hinv, hnat]
    rw [hcomm, hsign, one_mul, hPu]
  -- ## 6. 组装
  have hresD : Polynomial.resultant u D = Polynomial.resultant u P * Polynomial.resultant u Q := by
    rw [hQ]
    exact resultant_mul_right_nat hPne0 hQne0
  have hchiC : etaQ (F := F) (Polynomial.resultant u D) = -1 := by
    rw [hresD, hresQ, mul_one, hresP]
    have hchi : quadraticChar F (Polynomial.resultant P f) = -1 := hfchi
    simp [etaQ, hchi]
  refine ⟨u, hum, ?_, hchiC⟩
  -- `res(u, D) ≠ 0`（因为 `η` 取值为 `−1`），故 `u` 与 `D` 互素
  have hne : Polynomial.resultant u D ≠ 0 := by
    intro h0
    rw [h0] at hchiC
    simp [etaQ] at hchiC
  by_contra hnc
  have hzero : Polynomial.resultant u D = 0 := by
    rw [Polynomial.resultant_eq_zero_iff]
    exact ⟨Or.inr hD.ne_zero, hnc⟩
  exact hne hzero

/-! ## 偶数次平方自由模的 `L(1) = 0` -/

/-- **偶数次平方自由模**：`D` 首一、平方自由、`deg D = d` 为正偶数时 `L(1) = 0`。

见证元由 `exists_witness_etaQ` 提供，`T = 0`（从而 `L(1) = 0`）由
`EvenWitness.sum_AQ_eq_zero_of_witness` 给出。 -/
theorem sum_AQ_eq_zero_of_squarefree_even {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp2 : p ≠ 2) {D : F[X]} {d : ℕ} (hD : D.Monic) (hd : D.natDegree = d) (hd0 : 0 < d)
    (hev : Even d) (hsf : Squarefree D) :
    (∑ n ∈ Finset.range d, AQ (chiResC D) n) = 0 := by
  have hk : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  obtain ⟨u, -, hcop, hchi⟩ := exists_witness_etaQ hev hD hd hd0 hsf hk
  exact sum_AQ_eq_zero_of_witness hp2 hev hD hd hd0 hcop hchi

end FormalDerivativeRiemann
