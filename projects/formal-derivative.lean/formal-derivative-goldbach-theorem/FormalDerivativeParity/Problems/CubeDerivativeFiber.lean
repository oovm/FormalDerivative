import FormalDerivativeParity.Problems.MonicDegreeFintype
import FormalDerivativeParity.Problems.PolynomialCubeDerivative

/-!
# 特征三：按导数分组的立方样本

`PolynomialCubeDerivative` 只给了分解的存在性与唯一性。本模块用 `Classical.choose` 固定
规范分解 `P = A³ + T B³ + T² C³`，并证明蓝图要求的纤维基数：

* `cubeA`、`cubeB`、`cubeC` 与 `cube_decomp_spec`：规范分解及其导数公式；
* `cube_decomp_eq_of`：任何显式分解都与规范分解逐槽相同；
* `card_derivative_fiber`：目标次数 `3c+2` 的首一样本按 `P ↦ P'` 分组，每个纤维恰有
  `3 ^ (c + 1)` 个元素（`A` 槽在次数 `< c+1` 的 `3^{c+1}` 个选择）。

这是 §4 “按导数把首一样本不重不漏地分组”在 `m ≡ 2 (mod 3)` 分支的计数结论。
它不提供任何素性下界。
-/

namespace FormalDerivativeParity

open Polynomial

section Canonical

/-- 规范立方分解的 `A` 槽。 -/
noncomputable def cubeA (P : (ZMod 3)[X]) : (ZMod 3)[X] :=
  Classical.choose (cube_decomposition_and_derivative P)

/-- 规范立方分解的 `B` 槽。 -/
noncomputable def cubeB (P : (ZMod 3)[X]) : (ZMod 3)[X] :=
  Classical.choose (Classical.choose_spec (cube_decomposition_and_derivative P))

/-- 规范立方分解的 `C` 槽。 -/
noncomputable def cubeC (P : (ZMod 3)[X]) : (ZMod 3)[X] :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (cube_decomposition_and_derivative P)))

/-- 规范分解给出原多项式与导数公式。 -/
theorem cube_decomp_spec (P : (ZMod 3)[X]) :
    P = cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3 ∧
      derivative P = cubeB P ^ 3 - X * cubeC P ^ 3 := by
  unfold cubeA cubeB cubeC
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (cube_decomposition_and_derivative P)))

/-- 任何显式分解都与规范分解逐槽相同。 -/
theorem cube_decomp_eq_of {P A B C : (ZMod 3)[X]}
    (h : P = A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3) :
    A = cubeA P ∧ B = cubeB P ∧ C = cubeC P := by
  have hspec := cube_decomp_spec P
  have h' : A ^ 3 + X * B ^ 3 + X ^ 2 * C ^ 3 =
      cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3 := by
    rw [← h]
    exact hspec.1
  exact cube_decomposition_unique h'

end Canonical

section Fiber

/-- 目标次数 `3c+2` 的首一多项式，其 `C` 槽首一。 -/
theorem cubeC_monic {P : (ZMod 3)[X]} {c : ℕ} (hPm : P.Monic)
    (hPd : natDegree P = 3 * c + 2) : (cubeC P).Monic := by
  classical
  have hspec := cube_decomp_spec P
  have hP' : natDegree (cubeA P ^ 3 + X * cubeB P ^ 3 + X ^ 2 * cubeC P ^ 3)
      = 3 * c + 2 := by
    rw [← hspec.1]
    exact hPd
  obtain ⟨-, hCdeg, -, -, -⟩ :=
    natDegree_dominant_sq (A := cubeA P) (B := cubeB P) (K := cubeC P) hP'
  have h1 : (cubeC P).coeff c = 1 := by
    have h2 : P.coeff (3 * c + 2) = (cubeC P).coeff c := by
      conv_lhs => rw [hspec.1]
      rw [coeff_three_k_add_two]
    rw [← h2, ← hPd, hPm.coeff_natDegree]
  rw [← hCdeg] at h1
  exact h1

/-- 目标次数 `3c+2` 的首一样本按导数分组，每个纤维恰有 `3 ^ (c + 1)` 个元素。 -/
theorem card_derivative_fiber {P₀ : (ZMod 3)[X]} {c : ℕ}
    (hP₀ : P₀.Monic) (hd₀ : P₀.natDegree = 3 * c + 2) :
    Nat.card {P : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = 3 * c + 2} //
        derivative P.1 = derivative P₀} = 3 ^ (c + 1) := by
  classical
  have hspec₀ := cube_decomp_spec P₀
  have hP₀' : natDegree (cubeA P₀ ^ 3 + X * cubeB P₀ ^ 3 + X ^ 2 * cubeC P₀ ^ 3)
      = 3 * c + 2 := by
    rw [← hspec₀.1]
    exact hd₀
  obtain ⟨hCne, hCdeg, hsqdeg, -, hB_lt⟩ :=
    natDegree_dominant_sq (A := cubeA P₀) (B := cubeB P₀) (K := cubeC P₀) hP₀'
  have hCmono : (cubeC P₀).Monic := cubeC_monic hP₀ hd₀
  have hC3 : (X ^ 2 * cubeC P₀ ^ 3).Monic := (monic_X_pow 2).mul (hCmono.pow 3)
  have hC3deg : natDegree (X ^ 2 * cubeC P₀ ^ 3) = 3 * c + 2 := hsqdeg
  -- 纤维元素的 `A` 槽次数不超过 `c`
  have hA_le : ∀ (P : (ZMod 3)[X]), P.Monic → P.natDegree = 3 * c + 2 →
      derivative P = derivative P₀ → natDegree (cubeA P) ≤ c := by
    intro P _ hPd hPderiv
    have hspecP := cube_decomp_spec P
    have hBC : cubeB P = cubeB P₀ ∧ cubeC P = cubeC P₀ := by
      refine cube_terms_of_derivative (A := cubeA P) (A' := cubeA P₀) ?_
      rw [← hspecP.1, ← hspec₀.1]
      exact hPderiv
    have hP_eq : P = cubeA P ^ 3 + X * cubeB P₀ ^ 3 + X ^ 2 * cubeC P₀ ^ 3 :=
      hspecP.1.trans (by rw [hBC.1, hBC.2])
    by_contra hle
    have hgt : c < natDegree (cubeA P) := by omega
    have hAne : cubeA P ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hgt
      omega
    have hA3deg : natDegree (cubeA P ^ 3) = 3 * natDegree (cubeA P) :=
      natDegree_pow' (p := cubeA P) (n := 3) (pow_ne_zero 3 (fun h0 =>
        hAne (Polynomial.leadingCoeff_eq_zero.mp h0)))
    have hgt' : 3 * c + 2 < natDegree (cubeA P ^ 3) := by
      rw [hA3deg]
      omega
    have hcoefA : (cubeA P ^ 3).coeff (natDegree (cubeA P ^ 3)) ≠ 0 := by
      rw [coeff_natDegree]
      exact fun h0 => pow_ne_zero 3 hAne (Polynomial.leadingCoeff_eq_zero.mp h0)
    have hcoefB : (X * cubeB P₀ ^ 3).coeff (natDegree (cubeA P ^ 3)) = 0 := by
      refine coeff_X_mul_cube_eq_zero ?_ ?_
      · rw [hA3deg]
        omega
      · rw [hA3deg]
        have hsub : 3 * natDegree (cubeA P) - 1 = 3 * (natDegree (cubeA P) - 1) + 2 := by
          omega
        rw [hsub]
        omega
    have hcoefC : (X ^ 2 * cubeC P₀ ^ 3).coeff (natDegree (cubeA P ^ 3)) = 0 := by
      refine coeff_X_sq_mul_cube_eq_zero ?_ ?_
      · rw [hA3deg]
        omega
      · rw [hA3deg]
        have hsub : 3 * natDegree (cubeA P) - 2 = 3 * (natDegree (cubeA P) - 1) + 1 := by
          omega
        rw [hsub]
        omega
    have hzero : P.coeff (natDegree (cubeA P ^ 3)) = 0 :=
      coeff_eq_zero_of_natDegree_lt (p := P) (n := natDegree (cubeA P ^ 3)) (by omega)
    have hcoef : P.coeff (natDegree (cubeA P ^ 3)) =
        (cubeA P ^ 3).coeff (natDegree (cubeA P ^ 3)) := by
      have hc := congrArg (fun q : (ZMod 3)[X] => q.coeff (natDegree (cubeA P ^ 3))) hP_eq
      rw [coeff_add, coeff_add, hcoefB, hcoefC] at hc
      simpa using hc
    rw [hcoef] at hzero
    exact hcoefA hzero
  -- 双射：纤维 ↔ 次数 `< c+1` 的 `A`
  let toFun : {P : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = 3 * c + 2} //
      derivative P.1 = derivative P₀} → Polynomial.degreeLT (ZMod 3) (c + 1) :=
    fun P => ⟨cubeA P.1, mem_degreeLT.mpr (by
      have h := hA_le P.1 P.1.2.1 P.1.2.2 P.2
      rcases eq_or_ne (cubeA P.1) 0 with h0 | h0
      · rw [h0]
        simp
      · rw [degree_eq_natDegree h0]
        have h' := Nat.lt_succ_of_le h
        exact_mod_cast h')⟩
  let invFun : Polynomial.degreeLT (ZMod 3) (c + 1) →
      {P : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = 3 * c + 2} //
        derivative P.1 = derivative P₀} :=
    fun A => by
      have hAdeg : (A : (ZMod 3)[X]).degree < ((c + 1 : ℕ) : WithBot ℕ) :=
        mem_degreeLT.mp A.2
      have hAnat : natDegree (A : (ZMod 3)[X]) ≤ c := by
        rcases eq_or_ne (A : (ZMod 3)[X]) 0 with h0 | h0
        · rw [h0]
          simp
        · have h := (natDegree_lt_iff_degree_lt h0).mpr (by
            rw [show ((c + 1 : ℕ) : WithBot ℕ) = (((c + 1 : ℕ)) : WithBot ℕ) from rfl]
            exact hAdeg)
          omega
      have hA3_le : natDegree ((A : (ZMod 3)[X]) ^ 3) ≤ 3 * c := by
        rcases eq_or_ne (A : (ZMod 3)[X]) 0 with h0 | h0
        · rw [h0]
          simp
        · rw [natDegree_pow' (p := (A : (ZMod 3)[X])) (n := 3) (pow_ne_zero 3 (fun h1 =>
            h0 (Polynomial.leadingCoeff_eq_zero.mp h1)))]
          omega
      have hlow_lt : natDegree ((A : (ZMod 3)[X]) ^ 3 + X * cubeB P₀ ^ 3) <
          natDegree (X ^ 2 * cubeC P₀ ^ 3) := by
        rw [hC3deg]
        have hle : natDegree ((A : (ZMod 3)[X]) ^ 3 + X * cubeB P₀ ^ 3) ≤ 3 * c + 1 := by
          refine le_trans (natDegree_add_le _ _) (max_le_iff.mpr ⟨by omega, by omega⟩)
        omega
      obtain ⟨hmono, hnatdeg⟩ := monic_add_of_natDegree_lt
        (P := X ^ 2 * cubeC P₀ ^ 3) (h := (A : (ZMod 3)[X]) ^ 3 + X * cubeB P₀ ^ 3)
        hC3 hlow_lt
      refine ⟨⟨X ^ 2 * cubeC P₀ ^ 3 + ((A : (ZMod 3)[X]) ^ 3 + X * cubeB P₀ ^ 3),
        hmono, hnatdeg.trans hC3deg⟩, ?_⟩
      rw [hspec₀.2]
      rw [derivative_add, derivative_add, derivative_X_sq_mul_cube, derivative_X_mul_cube,
        derivative_cube]
      ring
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    have hspecx := cube_decomp_spec x.1.1
    have hBC : cubeB x.1.1 = cubeB P₀ ∧ cubeC x.1.1 = cubeC P₀ := by
      refine cube_terms_of_derivative (A := cubeA x.1.1) (A' := cubeA P₀) ?_
      rw [← hspecx.1, ← hspec₀.1]
      exact x.2
    show X ^ 2 * cubeC P₀ ^ 3 + (cubeA x.1.1 ^ 3 + X * cubeB P₀ ^ 3) = x.1.1
    conv_rhs => rw [hspecx.1]
    rw [← hBC.1, ← hBC.2]
    ring
  have hright : Function.RightInverse invFun toFun := by
    intro A
    apply Subtype.ext
    show cubeA (X ^ 2 * cubeC P₀ ^ 3 +
      ((A : (ZMod 3)[X]) ^ 3 + X * cubeB P₀ ^ 3)) = (A : (ZMod 3)[X])
    have hval : X ^ 2 * cubeC P₀ ^ 3 + ((A : (ZMod 3)[X]) ^ 3 + X * cubeB P₀ ^ 3) =
        (A : (ZMod 3)[X]) ^ 3 + X * cubeB P₀ ^ 3 + X ^ 2 * cubeC P₀ ^ 3 := by
      ring
    have hspec := cube_decomp_eq_of hval
    exact hspec.1.symm
  have hcard : Nat.card {P : {p : (ZMod 3)[X] // p.Monic ∧ p.natDegree = 3 * c + 2} //
      derivative P.1 = derivative P₀} = Nat.card (Polynomial.degreeLT (ZMod 3) (c + 1)) :=
    Nat.card_congr { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright }
  rw [hcard, Nat.card_eq_fintype_card,
    Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 3) (c + 1)).toEquiv]
  simp

end Fiber

-- 公理审计
#print axioms cube_decomp_spec
#print axioms cube_decomp_eq_of
#print axioms card_derivative_fiber

end FormalDerivativeParity
