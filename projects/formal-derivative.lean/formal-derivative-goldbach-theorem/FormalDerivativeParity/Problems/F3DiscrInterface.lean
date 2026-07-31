import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import FormalDerivativeParity.Problems.F3DiscrParityCore
import FormalDerivativeParity.Problems.F3DiscrVandermonde
import FormalDerivativeParity.Problems.F3FrobeniusOrbit

/-!
# 判别式奇偶接口：偶次首一不可约 $\Rightarrow$ 判别式非平方

本模块把前三块装配成完整的判别式奇偶接口：

* `discr_map_algebraMap`：判别式与常系数扩张相容，
  $\operatorname{disc}(P\otimes L)=\operatorname{map}(\operatorname{disc}P)$；
* `not_isSquare_discr_of_irreducible`：$K$ 为有限域、$2\ne0$、$P\in K[X]$ 首一不可约且
  $\deg P$ 为偶数，则 $P$ 的判别式在 $K$ 中不是平方。

证明路线：取分裂域 $L$ 与一根 $\alpha$，令 $r_i=\alpha^{q^i}$（$i<\deg P$）。
`frobenius_orbit_injective` 给出 $r$ 单射；由 $P$ 在 $L$ 分裂与次数账得
$P=\prod_i(X-r_i)$；`discr_prod_linear` 给出 $\operatorname{disc}P=\det\mathrm{VDM}(r)^2$；
Frobenius $\sigma$ 把 $r$ 循环移位，$n$ 偶时 `frobenius_vandermonde_sign` 给出
$\sigma(\det\mathrm{VDM})=-\det\mathrm{VDM}$；最后由 `not_isSquare_of_vandermonde_cycle` 收尾。
-/

namespace FormalDerivativeParity

open Polynomial

set_option linter.style.haveILetI false

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **判别式与常系数扩张相容**：
$(P\otimes L)$ 的判别式等于 $P$ 的判别式在 $L$ 中的像。 -/
theorem discr_map_algebraMap {P : K[X]} (hdeg : 0 < P.degree) :
    (P.map (algebraMap K L)).discr = algebraMap K L P.discr := by
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hdeg' : 0 < (P.map (algebraMap K L)).degree := by
    rwa [degree_map_eq_of_injective hinj]
  have hnk : (P.map (algebraMap K L)).natDegree = P.natDegree :=
    natDegree_map_eq_of_injective hinj P
  have hlc : algebraMap K L P.leadingCoeff = (P.map (algebraMap K L)).leadingCoeff := by
    rw [leadingCoeff_map_of_injective hinj]
  have hPne : P ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hmap := congrArg (algebraMap K L) (resultant_deriv (f := P) hdeg)
  simp only [map_mul, map_pow, map_neg, map_one] at hmap
  rw [show algebraMap K L (P.resultant (derivative P) P.natDegree (P.natDegree - 1)) =
      (P.map (algebraMap K L)).resultant ((derivative P).map (algebraMap K L))
        P.natDegree (P.natDegree - 1) from
    (resultant_map_map P (derivative P) P.natDegree (P.natDegree - 1)
      (algebraMap K L)).symm] at hmap
  rw [← derivative_map P (algebraMap K L)] at hmap
  rw [← hnk, hlc] at hmap
  have h2 := resultant_deriv (f := P.map (algebraMap K L)) hdeg'
  rw [h2] at hmap
  have ha : ((-1 : L) ^ ((P.map (algebraMap K L)).natDegree *
      ((P.map (algebraMap K L)).natDegree - 1) / 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hb : (P.map (algebraMap K L)).leadingCoeff ≠ 0 := by
    rw [← hlc]
    exact fun h => (leadingCoeff_ne_zero.mpr hPne)
      ((algebraMap K L).injective (h.trans (map_zero _).symm))
  exact mul_left_cancel₀ (mul_ne_zero ha hb) hmap

/-- **判别式奇偶接口（分裂域形式）**：设 $L/K$ 是 $P$ 的分裂域、$L/K$ 代数、
$K$ 有限、$2\ne0$；若首一 $P$ 不可约且次数为偶数，则 $\operatorname{disc}P$ 非平方。 -/
theorem not_isSquare_discr_of_irreducible_aux [Fintype K] {P : K[X]}
    [IsSplittingField K L P] [Algebra.IsAlgebraic K L]
    (hP : Irreducible P) (hmonic : P.Monic) (heven : Even P.natDegree) (h2 : (2 : K) ≠ 0) :
    ¬ IsSquare P.discr := by
  classical
  generalize hn_def : P.natDegree = n at heven
  have hnpos : 0 < n := by
    rw [← hn_def]
    exact hP.natDegree_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hnpos)
  -- 现在 `n = m + 1`，且 `hn_def : P.natDegree = m + 1`
  have hdeg : 0 < P.degree := by
    rw [← natDegree_pos_iff_degree_pos, hn_def]
    omega
  have hsplits : Splits (P.map (algebraMap K L)) := IsSplittingField.splits L P
  -- 取一根 α
  have hmapdeg : (P.map (algebraMap K L)).degree ≠ 0 := by
    rw [degree_map_eq_of_injective (algebraMap K L).injective]
    exact ne_of_gt hdeg
  obtain ⟨α, hαeval⟩ := hsplits.exists_eval_eq_zero hmapdeg
  have hα : aeval α P = 0 := by
    rw [← eval_map_algebraMap]
    exact hαeval
  -- 轨道
  let r : Fin (m + 1) → L := fun i => α ^ (Nat.card K ^ (i : ℕ))
  have hr_inj : Function.Injective r := by
    intro i j hij
    have key := frobenius_orbit_injective (k := K) (L := L) hP hmonic hα
    have hij' : (fun i : Fin P.natDegree => α ^ (Nat.card K ^ (i : ℕ))) (Fin.cast hn_def.symm i)
        = (fun i : Fin P.natDegree => α ^ (Nat.card K ^ (i : ℕ))) (Fin.cast hn_def.symm j) := by
      exact hij
    exact Fin.cast_injective hn_def.symm (key hij')
  have hr_root : ∀ i : Fin (m + 1), aeval (r i) P = 0 := fun i =>
    aeval_frobenius_iterate_of_aeval_eq_zero hα (i : ℕ)
  -- 周期：α^{q^{m+1}} = α
  have hper : α ^ (Nat.card K ^ (m + 1)) = α := by
    have hdvd : P ∣ X ^ (Nat.card K ^ (m + 1)) - X := by
      refine (hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := m + 1)).mp ?_
      rw [hn_def]
    obtain ⟨Q, hQ⟩ := hdvd
    have hzero : aeval α ((X : K[X]) ^ (Nat.card K ^ (m + 1)) - X) = 0 := by
      rw [hQ, map_mul, hα, zero_mul]
    simpa [sub_eq_zero] using hzero
  -- 多项式相等：P.map = ∏ (X - r_i)
  have hPmap_monic : (P.map (algebraMap K L)).Monic := hmonic.map (algebraMap K L)
  have hPmap_ne : (P.map (algebraMap K L)) ≠ 0 := hPmap_monic.ne_zero
  have hPmap_deg : (P.map (algebraMap K L)).natDegree = m + 1 := by
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective, hn_def]
  let s : Multiset L := Finset.univ.val.map r
  have hs_nodup : s.Nodup := Finset.univ.nodup.map (f := r) hr_inj
  have hle : s ≤ (P.map (algebraMap K L)).roots := by
    rw [Multiset.le_iff_subset hs_nodup]
    intro x hx
    simp only [s, Multiset.mem_map, Finset.mem_val] at hx
    obtain ⟨i, -, rfl⟩ := hx
    refine mem_roots'.mpr ⟨hPmap_ne, ?_⟩
    show (P.map (algebraMap K L)).eval (r i) = 0
    rw [eval_map_algebraMap]
    exact hr_root i
  have hs_card : s.card = m + 1 := by
    simp [s]
  have hroots_card : (P.map (algebraMap K L)).roots.card = m + 1 := by
    rw [← hsplits.natDegree_eq_card_roots, hPmap_deg]
  have hroots_eq : (P.map (algebraMap K L)).roots = s := by
    have h := Multiset.eq_of_le_of_card_le hle (by rw [hroots_card, hs_card])
    exact h.symm
  have hPmap_eq : P.map (algebraMap K L) = ∏ i : Fin (m + 1), (X - C (r i) : L[X]) := by
    rw [hsplits.eq_prod_roots_of_monic hPmap_monic, hroots_eq]
    show ((Finset.univ.val.map r).map (fun a => (X - C a : L[X]))).prod = _
    rw [Multiset.map_map]
    rfl
  -- 判别式 = Vandermonde 平方
  have hdiscr_map : (P.map (algebraMap K L)).discr = algebraMap K L P.discr :=
    discr_map_algebraMap hdeg
  have hdiscr_prod : (∏ i : Fin (m + 1), (X - C (r i) : L[X])).discr =
      (Matrix.vandermonde r).det ^ 2 :=
    discr_prod_linear (by omega) r
  have hc : (Matrix.vandermonde r).det ^ 2 = algebraMap K L P.discr := by
    rw [← hdiscr_prod, ← hPmap_eq, hdiscr_map]
  have hdet_ne : (Matrix.vandermonde r).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hr_inj
  -- Frobenius 循环移位
  let σ : L ≃ₐ[K] L := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have hσ : ∀ i : Fin (m + 1), σ (r i) = r (finRotate (m + 1) i) := by
    intro i
    have h1 : σ (r i) = α ^ (Nat.card K ^ ((i : ℕ) + 1)) := by
      have hcoe := congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic K L) (r i)
      rw [hcoe, ← Nat.card_eq_fintype_card]
      show (α ^ (Nat.card K ^ (i : ℕ))) ^ Nat.card K = _
      rw [← pow_mul, ← pow_succ]
    rw [h1]
    show α ^ (Nat.card K ^ ((i : ℕ) + 1)) = r (finRotate (m + 1) i)
    show α ^ (Nat.card K ^ ((i : ℕ) + 1)) =
      α ^ (Nat.card K ^ ((finRotate (m + 1) i : Fin (m + 1)) : ℕ))
    rw [coe_finRotate i]
    by_cases hlast : i = Fin.last m
    · have hi : (i : ℕ) = m := by rw [hlast]; rfl
      rw [ite_eq_left hlast, hi, pow_zero, pow_one]
      exact hper
    · rw [ite_eq_right hlast]
  have h2L : (2 : L) ≠ 0 := by
    intro h
    apply h2
    have h' : algebraMap K L (2 : K) = algebraMap K L 0 := by
      rw [map_zero, map_ofNat]
      exact h
    exact (algebraMap K L).injective h'
  exact not_isSquare_of_vandermonde_cycle σ heven (by omega) r hσ P.discr hc hdet_ne h2L

/-- **判别式奇偶接口**：有限域 $K$（$2\ne0$）上首一不可约偶次多项式 $P$ 的判别式
在 $K$ 中不是平方。 -/
theorem not_isSquare_discr_of_irreducible [Fintype K] {P : K[X]} (hP : Irreducible P)
    (hmonic : P.Monic) (heven : Even P.natDegree) (h2 : (2 : K) ≠ 0) :
    ¬ IsSquare P.discr := by
  have hsplit' : IsSplittingField K P.SplittingField P := inferInstance
  haveI := hsplit'
  have halg' : Algebra.IsAlgebraic K P.SplittingField :=
    Algebra.IsAlgebraic.of_finite K P.SplittingField
  haveI := halg'
  exact not_isSquare_discr_of_irreducible_aux (L := P.SplittingField) hP hmonic heven h2

end FormalDerivativeParity
