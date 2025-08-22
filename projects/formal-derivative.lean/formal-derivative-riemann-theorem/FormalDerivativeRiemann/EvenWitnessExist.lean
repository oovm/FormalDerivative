import FormalDerivativeRiemann.EvenWitness
import Mathlib.FieldTheory.SplittingField.Construction

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 偶数次见证元（一）：首一不可约因子

`T = 0` 的最终缺口是见证元 `u`（与 `D` 互素、`η(res(u, D)) = −1`）的存在性。
构造从 `D` 的一个**首一不可约因子** `P` 出发：取分裂域 `K = SplittingField D`
中的根 `a`，则 `P := minpoly F a` 自动首一、不可约，且 `P ∣ D`。

* `exists_monic_irreducible_dvd`：首一非常数 `D` 有首一不可约因子。
-/

namespace FormalDerivativeRiemann

open Polynomial IntermediateField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **首一不可约因子**：首一、次数正的 `D` 有首一不可约因子 `P ∣ D`。

取分裂域中的根 `a`，`P = minpoly F a`。 -/
theorem exists_monic_irreducible_dvd {D : F[X]} (hD : D.Monic) (hd0 : 0 < D.natDegree) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P ∣ D := by
  classical
  haveI : Fintype (Polynomial.SplittingField D) := Fintype.ofFinite _
  haveI : DecidableEq (Polynomial.SplittingField D) := Classical.decEq _
  set K := Polynomial.SplittingField D with hK
  -- `D` 在 `K` 上分裂
  have hsplits : (D.map (algebraMap F K)).Splits := Polynomial.SplittingField.splits D
  have hdeg : (D.map (algebraMap F K)).natDegree = D.natDegree := by
    rw [Polynomial.natDegree_map_of_leadingCoeff_ne_zero (algebraMap F K) (by
      rw [Polynomial.Monic.leadingCoeff hD]; simp)]
  have hne : D.map (algebraMap F K) ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  have hdegne : (D.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hne, hdeg]
    exact_mod_cast hd0.ne'
  obtain ⟨a, ha⟩ := hsplits.exists_eval_eq_zero hdegne
  have haint : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  refine ⟨minpoly F a, minpoly.monic haint, minpoly.irreducible haint, ?_⟩
  refine minpoly.dvd F a ?_
  rw [Polynomial.aeval_def, ← Polynomial.eval_map]
  exact ha

/-! ## 根处的范数—二次特征（指数 1） -/

/-- **`P = minpoly F a` 的根处**：`K = F⟮a⟯`、`x = gen`，则
`η_K(v(x)) = η_F(res(P, v)) = chiRes v P`（指数 `[K:F]/deg P = 1`）。 -/
theorem quadraticChar_aeval_gen_eq_chiRes {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
    [PerfectField k] [Field K] [Fintype K] [DecidableEq K] [Algebra k K]
    (x : K) [Fintype ↥k⟮x⟯] [DecidableEq ↥k⟮x⟯] (hk : ringChar k ≠ 2) (f : k[X]) :
    quadraticChar ↥k⟮x⟯ (aeval (IntermediateField.AdjoinSimple.gen k x) f)
      = chiRes f (minpoly k x) := by
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k ↥k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have hfin : Module.finrank k ↥k⟮x⟯ = (minpoly k x).natDegree :=
    IntermediateField.adjoin.finrank hx
  have hcard1 : Fintype.card ↥k⟮x⟯ = Fintype.card k ^ Module.finrank k ↥k⟮x⟯ :=
    Module.card_eq_pow_finrank (K := k) (V := ↥k⟮x⟯)
  have hcard : Fintype.card ↥k⟮x⟯ = Fintype.card k ^ (minpoly k x).natDegree := by
    rw [hcard1, hfin]
  have hn : 1 ≤ (minpoly k x).natDegree := minpoly.natDegree_pos hx
  have h := quadraticChar_aeval_eq_chiResGen (k := k) (K := ↥k⟮x⟯) f hk
    (minpoly k x).natDegree hn hcard hfin (IntermediateField.AdjoinSimple.gen k x)
  rw [IntermediateField.minpoly_gen] at h
  rwa [Nat.div_self (by omega), pow_one] at h

/-! ## `res` 特征取 −1 的多项式 -/

/-- **存在 `f` 使 `η_F(res(P, f)) = −1`**（`P` 首一不可约、正次数）。

用 `K = AdjoinRoot P`：`quadraticChar_exists_neg_one` 给出 `y ∈ K`，
`AdjoinRoot.mk_surjective` 把 `y` 写成 `mk P f = aeval (root P) f`，
再用指数为 `1` 的范数—结式恒等式（`quadraticChar_aeval_eq_chiResGen`）。 -/
theorem exists_chiRes_eq_neg_one {p : ℕ} [Fact p.Prime] [CharP F p] {P : F[X]}
    (hP : P.Monic) (hirr : Irreducible P) (hdeg : 0 < P.natDegree) (hk : ringChar F ≠ 2) :
    ∃ f : F[X], chiRes f P = -1 := by
  classical
  haveI : Fact (Irreducible P) := ⟨hirr⟩
  haveI : Fintype (AdjoinRoot P) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasis' hP).basis.equivFun.symm.toEquiv
  haveI : DecidableEq (AdjoinRoot P) := Classical.decEq _
  have hk' : ringChar (AdjoinRoot P) ≠ 2 := by
    rw [← Algebra.ringChar_eq F (AdjoinRoot P)]
    exact hk
  obtain ⟨y, hy⟩ := quadraticChar_exists_neg_one (F := AdjoinRoot P) hk'
  obtain ⟨f, hf⟩ := AdjoinRoot.mk_surjective y
  refine ⟨f, ?_⟩
  -- 极小多项式是 `P`
  have hmin : minpoly F (AdjoinRoot.root P) = P := by
    have h := AdjoinRoot.minpoly_root (f := P) hP.ne_zero
    rwa [hP.leadingCoeff, inv_one, Polynomial.C_1, mul_one] at h
  -- 次数与基数
  have hcard2 : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := by
    rw [Fintype.card_congr (AdjoinRoot.powerBasis' hP).basis.equivFun.toEquiv]
    simp
  have hfin : Module.finrank F (AdjoinRoot P) = P.natDegree := by
    have h1 : Fintype.card (AdjoinRoot P) = Fintype.card F ^ Module.finrank F (AdjoinRoot P) :=
      Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot P)
    exact Nat.pow_right_injective (by have := Fintype.one_lt_card (α := F); omega)
      (h1.symm.trans hcard2)
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := hcard2
  have hn : 1 ≤ P.natDegree := hdeg
  have hkey := quadraticChar_aeval_eq_chiResGen (k := F) (K := AdjoinRoot P) f hk
    P.natDegree hn hcard hfin (AdjoinRoot.root P)
  rw [AdjoinRoot.aeval_eq, hf, hmin, Nat.div_self (by omega), pow_one] at hkey
  rw [← hkey]
  exact hy

/-! ## 首一同次的见证多项式 -/

/-- **首一见证多项式**：`P` 首一不可约、正次数时，存在**首一**的 `deg P` 次多项式 `f`
使 `chiRes f P = −1`。

与 `exists_chiRes_eq_neg_one` 的差别：`f` 取成同余类中**唯一的首一同次代表**
（`X ^ m + r`，`deg r < m`），这样后续与 `P` 作结式时两次都用自然次数参数，
不需要首项系数修正。 -/
theorem exists_monic_chiRes_eq_neg_one {p : ℕ} [Fact p.Prime] [CharP F p] {P : F[X]}
    (hP : P.Monic) (hirr : Irreducible P) (hdeg : 0 < P.natDegree) (hk : ringChar F ≠ 2) :
    ∃ f : F[X], f.Monic ∧ f.natDegree = P.natDegree ∧ chiRes f P = -1 := by
  classical
  haveI : Fact (Irreducible P) := ⟨hirr⟩
  haveI : Fintype (AdjoinRoot P) :=
    Fintype.ofEquiv _ (AdjoinRoot.powerBasis' hP).basis.equivFun.symm.toEquiv
  haveI : DecidableEq (AdjoinRoot P) := Classical.decEq _
  have hk' : ringChar (AdjoinRoot P) ≠ 2 := by
    rw [← Algebra.ringChar_eq F (AdjoinRoot P)]
    exact hk
  obtain ⟨y, hy⟩ := quadraticChar_exists_neg_one (F := AdjoinRoot P) hk'
  have hP1 : P ≠ 1 := by
    rintro rfl
    rw [Polynomial.natDegree_one] at hdeg
    omega
  -- `y − root^m` 取原像，模 `P` 降到次数 `< m`
  obtain ⟨f₀, hf₀⟩ := AdjoinRoot.mk_surjective (y - AdjoinRoot.root P ^ P.natDegree)
  have hred : AdjoinRoot.mk P (f₀ %ₘ P) = y - AdjoinRoot.root P ^ P.natDegree := by
    rw [← hf₀, AdjoinRoot.mk_eq_mk]
    exact Polynomial.dvd_modByMonic_sub f₀ P
  have hrdeg_nat : (f₀ %ₘ P).natDegree < P.natDegree :=
    Polynomial.natDegree_modByMonic_lt f₀ hP hP1
  set r : F[X] := f₀ %ₘ P with hr
  have hrdeg : r.degree < (P.natDegree : WithBot ℕ) := by
    rcases eq_or_ne r 0 with h0 | h0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr hrdeg_nat
  refine ⟨X ^ P.natDegree + r, Polynomial.monic_X_pow_add hrdeg, ?_, ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  · have hz : AdjoinRoot.mk P (X ^ P.natDegree + r) = y := by
      have h1 : AdjoinRoot.mk P (X ^ P.natDegree) = AdjoinRoot.root P ^ P.natDegree := by
        rw [map_pow, AdjoinRoot.mk_X]
      rw [map_add, h1, hr, hred]
      abel
    have hmin : minpoly F (AdjoinRoot.root P) = P := by
      have h := AdjoinRoot.minpoly_root (f := P) hP.ne_zero
      rwa [hP.leadingCoeff, inv_one, Polynomial.C_1, mul_one] at h
    have hcard : Fintype.card (AdjoinRoot P) = Fintype.card F ^ P.natDegree := by
      rw [Fintype.card_congr (AdjoinRoot.powerBasis' hP).basis.equivFun.toEquiv]
      simp
    have hfin : Module.finrank F (AdjoinRoot P) = P.natDegree := by
      have h1 : Fintype.card (AdjoinRoot P) = Fintype.card F ^ Module.finrank F (AdjoinRoot P) :=
        Module.card_eq_pow_finrank (K := F) (V := AdjoinRoot P)
      exact Nat.pow_right_injective (by have := Fintype.one_lt_card (α := F); omega)
        (h1.symm.trans hcard)
    have hkey := quadraticChar_aeval_eq_chiResGen (k := F) (K := AdjoinRoot P)
      (X ^ P.natDegree + r) hk P.natDegree hdeg hcard hfin (AdjoinRoot.root P)
    rw [AdjoinRoot.aeval_eq, hz, hmin, Nat.div_self (by omega), pow_one] at hkey
    rw [← hkey]
    exact hy

end FormalDerivativeRiemann