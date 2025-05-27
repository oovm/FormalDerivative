import FormalDerivativeRiemann.GeneralCubicChar
import FormalDerivativeRiemann.NormResultant
import Mathlib.RingTheory.Polynomial.Resultant.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 混合三次模的特征因子分解

设 `f = (X-c)·g`，其中 `g` 是首一二次多项式。对首一二次 `P`，本文件证明

`χ_f(P) = η(P(c)) · χ_g(P)`。

证明：`Res(P,(X-c)g) = Res(P,X-c)·Res(P,g)`（`resultant_mul_right`），
`Res(P,X-c)=P(c)`（`resultant_X_sub_C_right`，次数为偶抵消符号），
而 `χ_g(P)=η(Res(P,g))`。

这为混合情形把 `A_2` 归约为 `k × k(γ)` 上的仿射平面特征和铺路。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- 混合分解下首一二次式的特征因子分解。 -/
theorem chiResC_mixed_factor (c : k) (g P : k[X]) (hg : g.Monic)
    (hdeg : g.natDegree = 2) (hP : P.Monic) (hdegP : P.natDegree = 2) :
    chiResC ((X - C c) * g) P = etaC k (P.eval c) * chiResC g P := by
  classical
  unfold chiResC chiRes
  have hmul : P.resultant ((X - C c) * g) = P.resultant (X - C c) * P.resultant g := by
    have h := resultant_mul_right (f := P) (g₁ := X - C c) (g₂ := g) (m := 2)
      (by rw [hdegP])
    rw [natDegree_X_sub_C, hdeg] at h
    rw [show ((X - C c : k[X]) * g).natDegree = 1 + 2 by
        rw [(monic_X_sub_C c).natDegree_mul hg, natDegree_X_sub_C, hdeg],
      show (X - C c : k[X]).natDegree = 1 from natDegree_X_sub_C c,
      show g.natDegree = 2 from hdeg,
      show P.natDegree = 2 from hdegP]
    exact h
  have hxc : P.resultant (X - C c) = P.eval c := by
    have h := resultant_X_sub_C_right (f := P) (r := c) (m := 2) (by rw [hdegP])
    simpa [hdegP] using h
  rw [hmul, map_mul, hxc, etaC_apply]
  push_cast
  ring

/-- **混合情形的 `A_2` 归约**：`A_2` 是 `k²` 上
`η(P(c))·χ_g(P)` 的和。 -/
theorem AQ_two_mixed_factor (c : k) (g : k[X]) (hg : g.Monic) (hdeg : g.natDegree = 2) :
    AQ (chiResC ((X - C c) * g)) 2
      = ∑ a : Fin 2 → k,
          etaC k ((monicOfG 2 a).eval c) * chiResC g (monicOfG 2 a) := by
  classical
  rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective 2 h)]
  exact Finset.sum_congr rfl (fun a _ => chiResC_mixed_factor c g (monicOfG 2 a) hg hdeg
    (monic_monicOfG 2 a) (natDegree_monicOfG 2 a))

section QuadraticNorm

/-- 不可约二次模 `g` 与首一二次 `P`：`χ_g(P) = η_{k(γ)}(P(γ))`，
其中 `γ = AdjoinRoot.root g`。 -/
theorem chiResC_quadratic_eq_etaK {g P : k[X]} [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hg : g.Monic) (hirr : Irreducible g)
    (hdeg : g.natDegree = 2) (hk : ringChar k ≠ 2) (_hP : P.Monic) (hdegP : P.natDegree = 2) :
    chiResC g P = etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) P) := by
  classical
  haveI : Module.Finite k (AdjoinRoot g) := hg.finite_adjoinRoot
  haveI : Finite (AdjoinRoot g) := Module.finite_of_finite k
  -- 维数与基数
  have hfin : Module.finrank k (AdjoinRoot g) = 2 := by
    change Module.finrank k (k[X] ⧸ Ideal.span {g}) = 2
    rw [finrank_quotient_span_eq_natDegree, hdeg]
  have hcard : Fintype.card (AdjoinRoot g) = Fintype.card k ^ 2 := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := k), hfin,
      Nat.card_eq_fintype_card]
  -- 极小多项式
  have hmin : minpoly k (AdjoinRoot.root g) = g := by
    rw [← AdjoinRoot.powerBasis_gen hg.ne_zero]
    exact AdjoinRoot.minpoly_powerBasis_gen_of_monic hg
  -- 子域上的范数—结式
  have hx : IsIntegral k (AdjoinRoot.root g) := Algebra.IsIntegral.isIntegral _
  haveI : FiniteDimensional k ↥(IntermediateField.adjoin k {AdjoinRoot.root g}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have hnormE := norm_aeval_gen_eq_resultant (k := k) (K := AdjoinRoot g)
    (E := AlgebraicClosure k) (x := AdjoinRoot.root g) hx (f := P)
  have hnormF : Algebra.norm k
        (aeval (IntermediateField.AdjoinSimple.gen k (AdjoinRoot.root g)) P)
      = g.resultant P := by
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [hnormE, hmin]
  -- 子域等于全空间
  have htop : IntermediateField.adjoin k {AdjoinRoot.root g} = ⊤ :=
    IntermediateField.adjoin_eq_top_of_algebra k {AdjoinRoot.root g}
      (AdjoinRoot.adjoinRoot_eq_top (R := k) (f := g))
  let eF : ↥(IntermediateField.adjoin k {AdjoinRoot.root g}) ≃ₐ[k] AdjoinRoot g :=
    (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
  have hgen_apply : eF (IntermediateField.AdjoinSimple.gen k (AdjoinRoot.root g))
      = AdjoinRoot.root g := by
    simp [eF]
  have hnormK : Algebra.norm k (aeval (AdjoinRoot.root g) P) = g.resultant P := by
    have h := Algebra.norm_eq_of_algEquiv eF
      (aeval (IntermediateField.AdjoinSimple.gen k (AdjoinRoot.root g)) P)
    rw [show eF (aeval (IntermediateField.AdjoinSimple.gen k (AdjoinRoot.root g)) P)
        = aeval (AdjoinRoot.root g) P by
      rw [← aeval_algHom_apply, hgen_apply]] at h
    rw [h, hnormF]
  -- 结式交换（次数为偶）
  have hcomm : P.resultant g = g.resultant P := by
    have h := resultant_comm (f := P) (g := g) (m := P.natDegree) (n := g.natDegree)
    rw [hdegP, hdeg] at h ⊢
    rw [h]
    norm_num
  -- 收尾
  have hq := quadraticChar_norm (k := k) (K := AdjoinRoot g) hk 2 (by norm_num) hcard
    (aeval (AdjoinRoot.root g) P)
  rw [hnormK] at hq
  unfold chiResC chiRes
  rw [hcomm, etaC_apply, ← hq]

/-- 混合情形的完整因子化：`χ_f(P)=η(P(c))·η_{k(γ)}(P(γ))`。 -/
theorem chiResC_mixed_eq_eta_etaK (c : k) {g P : k[X]} [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hg : g.Monic) (hirr : Irreducible g) (hdeg : g.natDegree = 2)
    (hk : ringChar k ≠ 2) (hP : P.Monic) (hdegP : P.natDegree = 2) :
    chiResC ((X - C c) * g) P
      = etaC k (P.eval c) * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) P) := by
  rw [chiResC_mixed_factor c g P hg hdeg hP hdegP,
    chiResC_quadratic_eq_etaK hg hirr hdeg hk hP hdegP]

/-- **混合情形 `A_2` 的 `k²` 精确归约**：
`A_2 = Σ_{a:k²} η(P_a(c))·η_{k(γ)}(P_a(γ))`。 -/
theorem AQ_two_mixed_eq_eta_sum (c : k) (g : k[X]) [Fact (Irreducible g)]
    [Fintype (AdjoinRoot g)] [DecidableEq (AdjoinRoot g)]
    (hg : g.Monic) (hirr : Irreducible g) (hdeg : g.natDegree = 2) (hk : ringChar k ≠ 2) :
    AQ (chiResC ((X - C c) * g)) 2
      = ∑ a : Fin 2 → k, etaC k ((monicOfG 2 a).eval c)
          * etaC (AdjoinRoot g) (aeval (AdjoinRoot.root g) (monicOfG 2 a)) := by
  classical
  rw [AQ, monicFinsetQ, Finset.sum_image (fun x _ y _ h => monicOfG_injective 2 h)]
  exact Finset.sum_congr rfl (fun a _ => chiResC_mixed_eq_eta_etaK c hg hirr hdeg hk
    (monic_monicOfG 2 a) (natDegree_monicOfG 2 a))

end QuadraticNorm

end FormalDerivativeRiemann
