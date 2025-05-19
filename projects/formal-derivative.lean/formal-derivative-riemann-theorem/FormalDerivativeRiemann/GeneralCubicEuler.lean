import FormalDerivativeRiemann.GeneralCubicNorm
import FormalDerivativeRiemann.GeneralCubicResidue
import FormalDerivativeRiemann.NormResultant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 任意三次模的 Euler 系数读数

对任意三次多项式 `f : k[X]`（不必分裂）与有限扩张 `K/k`（`#K=(#k)^j`），
证明逐元素等式

`η_K(f(x)) = χ_f(minpoly k x)^{j/d}`（`d = deg minpoly k x`），

其中 `χ_f(P)=η(Res(P,f))`。由此得到

`Σ_{x∈K} η_K(f(x)) = B_j`（`BQ (chiResC f) j`），

即 `GeneralCubicNorm.sum_quadraticChar_f_eq_BQ` 在任意三次 `f` 上的推广。
证明用 `NormResultant` 的范数—结式恒等式与 `quadraticChar_norm`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial IntermediateField
open scoped BigOperators

section NormEval

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k] [PerfectField k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K]

/-- **范数—结式恒等式（带幂）**：`N_{K/k}(f(x)) = Res(P,f)^{n/d}`，
`P = minpoly k x`，`n = [K:k]`，`d = deg P`。 -/
theorem norm_aeval_resultant (n : ℕ) (hfin : Module.finrank k K = n) (x : K) (f : k[X]) :
    Algebra.norm k (aeval x f)
      = ((minpoly k x).resultant f) ^ (n / (minpoly k x).natDegree) := by
  classical
  have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k ↥k⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
  have hdl : Module.finrank k ↥k⟮x⟯ = (minpoly k x).natDegree :=
    IntermediateField.adjoin.finrank hx
  have htower : Module.finrank k ↥k⟮x⟯ * Module.finrank ↥k⟮x⟯ K = Module.finrank k K :=
    Module.finrank_mul_finrank k ↥k⟮x⟯ K
  have hm : Module.finrank ↥k⟮x⟯ K = n / (minpoly k x).natDegree := by
    have hdpos : (minpoly k x).natDegree ≠ 0 := (minpoly.natDegree_pos hx).ne'
    rw [hdl, hfin] at htower
    exact Nat.eq_div_of_mul_eq_right hdpos htower
  have hinner : Algebra.norm k (aeval (IntermediateField.AdjoinSimple.gen k x) f)
      = (minpoly k x).resultant f := by
    apply (algebraMap k (AlgebraicClosure k)).injective
    exact norm_aeval_gen_eq_resultant (E := AlgebraicClosure k) x hx f
  have hgen : algebraMap ↥k⟮x⟯ K (IntermediateField.AdjoinSimple.gen k x) = x :=
    IntermediateField.AdjoinSimple.algebraMap_gen k x
  have hy : algebraMap ↥k⟮x⟯ K (aeval (IntermediateField.AdjoinSimple.gen k x) f)
      = aeval x f := by
    rw [← hgen]
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom k ↥k⟮x⟯ K)
      (IntermediateField.AdjoinSimple.gen k x) f).symm
  calc Algebra.norm k (aeval x f)
      = Algebra.norm k (algebraMap ↥k⟮x⟯ K
          (aeval (IntermediateField.AdjoinSimple.gen k x) f)) := by rw [hy]
    _ = Algebra.norm k (Algebra.norm ↥k⟮x⟯ (algebraMap ↥k⟮x⟯ K
          (aeval (IntermediateField.AdjoinSimple.gen k x) f))) := by
        rw [Algebra.norm_norm (R := k) (S := ↥k⟮x⟯) (A := K)]
    _ = Algebra.norm k ((aeval (IntermediateField.AdjoinSimple.gen k x) f)
          ^ Module.finrank ↥k⟮x⟯ K) := by
        rw [Algebra.norm_algebraMap]
    _ = (Algebra.norm k (aeval (IntermediateField.AdjoinSimple.gen k x) f))
          ^ Module.finrank ↥k⟮x⟯ K := map_pow _ _ _
    _ = ((minpoly k x).resultant f) ^ (n / (minpoly k x).natDegree) := by rw [hinner, hm]

/-- **逐元素等式**：`η_K(f(x)) = χ_f(P)^{n/d}`，`P = minpoly k x`。 -/
theorem quadraticChar_aeval_eq_chiResGen (f : k[X]) (hk : ringChar k ≠ 2) (n : ℕ) (hn : 1 ≤ n)
    (hcard : Fintype.card K = Fintype.card k ^ n) (hfin : Module.finrank k K = n) (x : K) :
    quadraticChar K (aeval x f)
      = chiRes f (minpoly k x) ^ (n / (minpoly k x).natDegree) := by
  rw [quadraticChar_norm hk n hn hcard (aeval x f), norm_aeval_resultant n hfin x f,
    map_pow]
  rfl

/-- **点数偏差按极小多项式分组**：`Σ_{x∈K} η_K(f(x)) = B_j`。 -/
theorem sum_quadraticChar_aeval_eq_BQ (f : k[X]) (j : ℕ) (hj : 1 ≤ j)
    (hk : ringChar k ≠ 2) (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((∑ x : K, quadraticChar K (aeval x f) : ℤ) : ℂ) = BQ (chiResC f) j := by
  classical
  have hfin : Module.finrank k K = j := finrank_eq_of_card_pow hcard
  push_cast
  have hstep : ∀ x : K, (quadraticChar K (aeval x f) : ℂ)
      = ∑ P ∈ irrMonicFinsetLEQ (k := k) j,
          (if minpoly k x = P then chiResC f P ^ (j / P.natDegree) else 0) := by
    intro x
    have hx : IsIntegral k x := Algebra.IsIntegral.isIntegral x
    have hmem : minpoly k x ∈ irrMonicFinsetLEQ (k := k) j := by
      rw [mem_irrMonicFinsetLEQ]
      exact ⟨minpoly.monic hx, minpoly.irreducible hx,
        Nat.le_of_dvd (by omega) (minpoly_natDegree_dvd_gen j hcard x)⟩
    rw [quadraticChar_aeval_eq_chiResGen f hk j hj hcard hfin x]
    push_cast
    rw [Finset.sum_eq_single (minpoly k x)]
    · rw [if_pos rfl]
      simp only [chiResC]
    · intro P _ hP
      rw [if_neg (fun h => hP h.symm)]
    · exact fun hnot => absurd hmem hnot
  rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_comm]
  have hinner : ∀ P ∈ irrMonicFinsetLEQ (k := k) j,
      (∑ x : K, (if minpoly k x = P then chiResC f P ^ (j / P.natDegree) else 0))
        = (if P.natDegree ∣ j
            then (P.natDegree : ℂ) * chiResC f P ^ (j / P.natDegree)
            else 0) := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLEQ.mp hP
    have hcard' := card_minpoly_fiber_gen j hcard hPm hPi
    rw [← Finset.sum_filter, Finset.sum_const, hcard', nsmul_eq_mul]
    by_cases hdj : P.natDegree ∣ j
    · rw [if_pos hdj, if_pos hdj]
    · rw [if_neg hdj, if_neg hdj, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner]
  exact sum_irrMonicFinsetLEQ_BQ (chiResC f) j hj

/-- **仿射点数偏差 = Euler 系数**（任意三次 `f`）：`N_aff(K) - #K = B_j`。 -/
theorem Naff_aeval_sub_card_eq_BQ (f : k[X]) (j : ℕ) (hj : 1 ≤ j) (hk : ringChar k ≠ 2)
    (hcard : Fintype.card K = Fintype.card k ^ j) :
    ((((univ.filter (fun p : K × K => p.2 ^ 2 = aeval p.1 f)).card : ℤ)
        - Fintype.card K : ℤ) : ℂ) = BQ (chiResC f) j := by
  classical
  have hkK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
  have h2 : ((univ.filter (fun p : K × K => p.2 ^ 2 = aeval p.1 f)).card : ℤ) - Fintype.card K
      = ∑ x : K, quadraticChar K (aeval x f) := by
    rw [card_pts_eq (K := K) hkK (fun x : K => aeval x f)]
    ring
  rw [h2]
  exact sum_quadraticChar_aeval_eq_BQ f j hj hk hcard

end NormEval

end FormalDerivativeRiemann
