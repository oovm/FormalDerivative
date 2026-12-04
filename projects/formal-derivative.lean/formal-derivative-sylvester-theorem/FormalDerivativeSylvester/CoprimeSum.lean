import FormalDerivativeSylvester.PerfectPolynomials

/-!
# 互素多项式的首一因子和具有乘法性

若 `A` 与 `B` 互素，则 `A * B` 的每个首一因子 `D` 唯一分解为
`gcd D A * gcd D B`。反过来，`C ∣ A` 与 `E ∣ B` 的乘积给出 `A * B` 的首一因子。
因此首一因子类型等价于两个因子类型的乘积，因子和也随之相乘。
-/

namespace FormalDerivativeSylvester

open Polynomial

noncomputable section

/-- 非零多项式与任意多项式的最大公因子仍可取为首一多项式。 -/
theorem monic_gcd_of_ne_zero_right {D A : F2Poly} (hA0 : A ≠ 0) :
    (gcd D A).Monic := by
  have hg0 : gcd D A ≠ 0 := gcd_ne_zero_of_right hA0
  have hm : (normalize (gcd D A)).Monic := monic_normalize hg0
  rwa [normalize_gcd] at hm

/-- 两个互素多项式的因子仍互素。 -/
theorem isCoprime_of_dvd_of_dvd {A B C E : F2Poly} (hAB : IsCoprime A B)
    (hCA : C ∣ A) (hEB : E ∣ B) : IsCoprime C E :=
  hAB.mono hCA hEB

/-- 若 `C ∣ A`、`E ∣ B` 且 `A`、`B` 互素，则 `gcd (C * E) A = C`。 -/
theorem gcd_mul_left_eq_of_coprime {A B C E : F2Poly}
    (hCm : C.Monic) (hCA : C ∣ A) (hAB : IsCoprime A B) (hEB : E ∣ B) :
    gcd (C * E) A = C := by
  have hAE : IsCoprime A E := hAB.of_isCoprime_of_dvd_right hEB
  have hGA : gcd (C * E) A ∣ A := gcd_dvd_right _ _
  have hGE : IsCoprime (gcd (C * E) A) E := hAE.of_isCoprime_of_dvd_left hGA
  have hGprod : gcd (C * E) A ∣ C * E := gcd_dvd_left _ _
  have hGC : gcd (C * E) A ∣ C := hGE.dvd_of_dvd_mul_right hGprod
  have hCG : C ∣ gcd (C * E) A :=
    dvd_gcd (dvd_mul_right C E) hCA
  exact dvd_antisymm_of_normalize_eq (normalize_gcd _ _) hCm.normalize_eq_self hGC hCG

/-- 若 `D ∣ A * B` 且 `A`、`B` 互素，则 `D = gcd D A * gcd D B`。 -/
theorem eq_gcd_mul_gcd_of_monic_dvd_mul {A B D : F2Poly}
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : IsCoprime A B)
    (hDm : D.Monic) (hDvd : D ∣ A * B) :
    D = gcd D A * gcd D B := by
  let C := gcd D A
  let E := gcd D B
  have hCm : C.Monic := monic_gcd_of_ne_zero_right hA0
  have hEm : E.Monic := monic_gcd_of_ne_zero_right hB0
  have hCE : IsCoprime C E :=
    isCoprime_of_dvd_of_dvd hAB (gcd_dvd_right D A) (gcd_dvd_right D B)
  have hCD : C ∣ D := gcd_dvd_left D A
  have hED : E ∣ D := gcd_dvd_left D B
  have hprodD : C * E ∣ D := hCE.mul_dvd hCD hED
  have hg : gcd D (A * B) = D :=
    (gcd_eq_left_iff D (A * B) hDm.normalize_eq_self).mpr hDvd
  have hDprod : D ∣ C * E := by
    rw [← hg]
    exact gcd_mul_dvd_mul_gcd D A B
  exact dvd_antisymm_of_normalize_eq hDm.normalize_eq_self
    (hCm.mul hEm).normalize_eq_self hDprod hprodD

/-- 两个首一因子的乘积是乘积的首一因子。 -/
def monicDivisorMul {A B : F2Poly} (C : MonicDivisor A) (E : MonicDivisor B) :
    MonicDivisor (A * B) :=
  ⟨C.1 * E.1, C.2.1.mul E.2.1, mul_dvd_mul C.2.2 E.2.2⟩

/-- 将 `A * B` 的首一因子映到它与 `A`、`B` 的最大公因子。 -/
def coprimeGcdMap {A B : F2Poly} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (_hAB : IsCoprime A B) (D : MonicDivisor (A * B)) :
    MonicDivisor A × MonicDivisor B :=
  (⟨gcd D.1 A, monic_gcd_of_ne_zero_right hA0, gcd_dvd_right _ _⟩,
   ⟨gcd D.1 B, monic_gcd_of_ne_zero_right hB0, gcd_dvd_right _ _⟩)

@[simp] theorem coprimeGcdMap_monicDivisorMul {A B : F2Poly}
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : IsCoprime A B)
    (C : MonicDivisor A) (E : MonicDivisor B) :
    coprimeGcdMap hA0 hB0 hAB (monicDivisorMul C E) = (C, E) := by
  apply Prod.ext
  · apply Subtype.ext
    exact gcd_mul_left_eq_of_coprime C.2.1 C.2.2 hAB E.2.2
  · apply Subtype.ext
    change gcd (C.1 * E.1) B = E.1
    rw [mul_comm C.1 E.1]
    exact gcd_mul_left_eq_of_coprime E.2.1 E.2.2 hAB.symm C.2.2

@[simp] theorem monicDivisorMul_coprimeGcdMap {A B : F2Poly}
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : IsCoprime A B)
    (D : MonicDivisor (A * B)) :
    monicDivisorMul (coprimeGcdMap hA0 hB0 hAB D).1
      (coprimeGcdMap hA0 hB0 hAB D).2 = D := by
  apply Subtype.ext
  exact (eq_gcd_mul_gcd_of_monic_dvd_mul hA0 hB0 hAB D.2.1 D.2.2).symm

/-- 互素时，`A * B` 的首一因子类型等价于 `A`、`B` 的首一因子类型的乘积。 -/
def coprimeDivisorEquiv {A B : F2Poly} (hA0 : A ≠ 0) (hB0 : B ≠ 0)
    (hAB : IsCoprime A B) :
    MonicDivisor (A * B) ≃ MonicDivisor A × MonicDivisor B where
  toFun := coprimeGcdMap hA0 hB0 hAB
  invFun := fun CE => monicDivisorMul CE.1 CE.2
  left_inv := monicDivisorMul_coprimeGcdMap hA0 hB0 hAB
  right_inv := fun CE => coprimeGcdMap_monicDivisorMul hA0 hB0 hAB CE.1 CE.2

/-- **互素首一因子和的乘法性。** -/
theorem monicDivisorSum_mul_of_isCoprime {A B : F2Poly}
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAB : IsCoprime A B) :
    monicDivisorSum (A * B) (mul_ne_zero hA0 hB0) =
      monicDivisorSum A hA0 * monicDivisorSum B hB0 := by
  classical
  letI hABFintype := monicDivisorFintype (A * B) (mul_ne_zero hA0 hB0)
  letI hAFintype := monicDivisorFintype A hA0
  letI hBFintype := monicDivisorFintype B hB0
  let e := coprimeDivisorEquiv hA0 hB0 hAB
  have hsum : ∑ D : MonicDivisor (A * B), D.1 =
      ∑ CE : MonicDivisor A × MonicDivisor B, CE.1.1 * CE.2.1 := by
    apply Fintype.sum_equiv e
    intro D
    exact eq_gcd_mul_gcd_of_monic_dvd_mul hA0 hB0 hAB D.2.1 D.2.2
  unfold monicDivisorSum
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_mul_sum]

end

end FormalDerivativeSylvester
