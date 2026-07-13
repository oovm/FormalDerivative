import FormalDerivativeSylvester.FourLocalSystem
import FormalDerivativeSylvester.DegreeEquations

set_option maxHeartbeats 12800000

/-!
# 五素因子候选的公共局部 Euler 系统

将五个原指数预先写成 `2*a, ..., 2*e`。每个局部几何和只由另外四个素位的
幂组成；本文件取出全部二十个右侧指数，并证明五个基素位的指数守恒与次数
方程。这里不附加任何次数配置。
-/

namespace FormalDerivativeSylvester

open Polynomial UniqueFactorizationMonoid Multiset

noncomputable section

/-- 两个互异首一不可约多项式之间没有整除关系。 -/
private theorem not_dvd_prime_of_ne
    {X Y : F2Poly} (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic) (hXY : X ≠ Y) : ¬ X ∣ Y := by
  intro hdvd
  exact hXY (eq_of_monic_of_associated hXM hYM
    ((hX.dvd_irreducible_iff_associated hY).mp hdvd))

/-- 互异首一不可约多项式不整除另一个素数的任意次幂。 -/
private theorem not_dvd_prime_pow_of_ne
    {X Y : F2Poly} (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic) (hXY : X ≠ Y) (n : ℕ) :
    ¬ X ∣ Y ^ n := by
  intro hdvd
  exact not_dvd_prime_of_ne hX hXM hY hYM hXY
    ((prime_of_irreducible hX).dvd_of_dvd_pow hdvd)

/-- 与三个素位均互异的素数不整除这三个素幂的乘积。 -/
private theorem not_dvd_three_pow_of_ne
    {X Y Z W : F2Poly}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W)
    (b c d : ℕ) : ¬ X ∣ Y ^ b * Z ^ c * W ^ d := by
  have hYb := not_dvd_prime_pow_of_ne hX hXM hY hYM hXY b
  have hZc := not_dvd_prime_pow_of_ne hX hXM hZ hZM hXZ c
  have hWd := not_dvd_prime_pow_of_ne hX hXM hW hWM hXW d
  intro hdvd
  rcases (prime_of_irreducible hX).dvd_or_dvd hdvd with hYZ | hWpow
  · rcases (prime_of_irreducible hX).dvd_or_dvd hYZ with hYpow | hZpow
    · exact hYb hYpow
    · exact hZc hZpow
  · exact hWd hWpow

/-- 与四个素位均互异的素数不整除这四个素幂的乘积。 -/
private theorem not_dvd_four_pow_of_ne
    {X Y Z W V : F2Poly}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W) (hXV : X ≠ V)
    (b c d e : ℕ) : ¬ X ∣ Y ^ b * Z ^ c * W ^ d * V ^ e := by
  have hYb := not_dvd_prime_pow_of_ne hX hXM hY hYM hXY b
  have hZc := not_dvd_prime_pow_of_ne hX hXM hZ hZM hXZ c
  have hWd := not_dvd_prime_pow_of_ne hX hXM hW hWM hXW d
  have hVe := not_dvd_prime_pow_of_ne hX hXM hV hVM hXV e
  intro hdvd
  rcases (prime_of_irreducible hX).dvd_or_dvd hdvd with hYZW | hVpow
  · rcases (prime_of_irreducible hX).dvd_or_dvd hYZW with hYZ | hWpow
    · rcases (prime_of_irreducible hX).dvd_or_dvd hYZ with hYpow | hZpow
      · exact hYb hYpow
      · exact hZc hZpow
    · exact hWd hWpow
  · exact hVe hVpow

/-- 四个互异首一不可约素幂的规范因子表。 -/
private theorem normalizedFactors_four_pow
    {Y Z W V : F2Poly}
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (b c d e : ℕ) :
    normalizedFactors (Y ^ b * Z ^ c * W ^ d * V ^ e) =
      replicate b Y + replicate c Z + replicate d W + replicate e V := by
  have hYb0 : Y ^ b ≠ 0 := pow_ne_zero b hY.ne_zero
  have hZc0 : Z ^ c ≠ 0 := pow_ne_zero c hZ.ne_zero
  have hWd0 : W ^ d ≠ 0 := pow_ne_zero d hW.ne_zero
  have hYZW0 : Y ^ b * Z ^ c * W ^ d ≠ 0 :=
    mul_ne_zero (mul_ne_zero hYb0 hZc0) hWd0
  rw [normalizedFactors_mul hYZW0 (pow_ne_zero e hV.ne_zero),
    normalizedFactors_three_pow hY hYM hZ hZM hW hWM b c d,
    normalizedFactors_pow, normalizedFactors_irreducible hV,
    hVM.normalize_eq_self, Multiset.nsmul_singleton]

/-- 五素幂完全式的首行：局部和只含其余四个素位。 -/
theorem exists_geomSum_eq_four_pow_of_oddPerfect_five_pow
    {X Y Z W V : F2Poly} (a b c d e : ℕ)
    {hF : X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e) ≠ 0}
    (hPerfect : OddPerfectPolynomial
      (X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e)) hF)
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W) (hXV : X ≠ V)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hYV : Y ≠ V)
    (hZW : Z ≠ W) (hZV : Z ≠ V) (hWV : W ≠ V) :
    ∃ u v w z : ℕ, geomSum X a = Y ^ u * Z ^ v * W ^ w * V ^ z := by
  let T := Y ^ b * Z ^ c * W ^ d * V ^ e
  have hYb0 : Y ^ b ≠ 0 := pow_ne_zero b hY.ne_zero
  have hZc0 : Z ^ c ≠ 0 := pow_ne_zero c hZ.ne_zero
  have hWd0 : W ^ d ≠ 0 := pow_ne_zero d hW.ne_zero
  have hVe0 : V ^ e ≠ 0 := pow_ne_zero e hV.ne_zero
  have hT0 : T ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hYb0 hZc0) hWd0) hVe0
  have hXnotT : ¬ X ∣ T :=
    not_dvd_four_pow_of_ne hX hXM hY hYM hZ hZM hW hWM hV hVM
      hXY hXZ hXW hXV b c d e
  have hXTcop : IsCoprime X T :=
    (prime_of_irreducible hX).coprime_iff_not_dvd.mpr hXnotT
  have hsupport : ∀ U ∈ normalizedFactors (geomSum X a),
      U = Y ∨ U = Z ∨ U = W ∨ U = V := by
    intro U hUmem
    have hUT : U ∈ normalizedFactors T :=
      mem_normalizedFactors_R_of_mem_normalizedFactors_geomSum
        a hPerfect hX hXM hT0 hXTcop hUmem
    rw [show T = Y ^ b * Z ^ c * W ^ d * V ^ e from rfl,
      normalizedFactors_four_pow hY hYM hZ hZM hW hWM hV hVM b c d e] at hUT
    simp only [mem_add, mem_replicate] at hUT
    rcases hUT with ((hUY | hUZ) | hUW) | hUV
    · exact Or.inl hUY.2
    · exact Or.inr (Or.inl hUZ.2)
    · exact Or.inr (Or.inr (Or.inl hUW.2))
    · exact Or.inr (Or.inr (Or.inr hUV.2))
  obtain ⟨u, v, w, z, hEq⟩ :=
    eq_four_pow_of_support_subset hY hYM hZ hZM hW hWM hV hVM
      hYZ hYW hYV hZW hZV hWV
      (geomSum_ne_zero hX a) (geomSum_monic hX hXM a) hsupport
  exact ⟨u, v, w, z, hEq.trans (by ring)⟩

/-- 首素位在五素幂乘积中的重数等于其指数。 -/
theorem multiplicity_head_five_pow
    {X Y Z W V : F2Poly}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W) (hXV : X ≠ V)
    (a b c d e : ℕ) :
    multiplicity X (X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e)) = a := by
  have hXa0 : X ^ a ≠ 0 := pow_ne_zero a hX.ne_zero
  have hYb0 : Y ^ b ≠ 0 := pow_ne_zero b hY.ne_zero
  have hZc0 : Z ^ c ≠ 0 := pow_ne_zero c hZ.ne_zero
  have hWd0 : W ^ d ≠ 0 := pow_ne_zero d hW.ne_zero
  have hVe0 : V ^ e ≠ 0 := pow_ne_zero e hV.ne_zero
  have hT0 : Y ^ b * Z ^ c * W ^ d * V ^ e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hYb0 hZc0) hWd0) hVe0
  rw [polynomialMultiplicity_mul X hX hXa0 hT0,
    multiplicity_pow_self_of_prime (prime_of_irreducible hX),
    multiplicity_eq_zero_of_not_dvd
      (not_dvd_four_pow_of_ne hX hXM hY hYM hZ hZM hW hWM hV hVM
        hXY hXZ hXW hXV b c d e), add_zero]

/-- 第一个素位在四素幂乘积中的重数。 -/
theorem multiplicity_first_four_pow
    {Y Z W V : F2Poly}
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hYV : Y ≠ V)
    (u v w z : ℕ) : multiplicity Y (Y ^ u * Z ^ v * W ^ w * V ^ z) = u := by
  have hYu0 : Y ^ u ≠ 0 := pow_ne_zero u hY.ne_zero
  have hZv0 : Z ^ v ≠ 0 := pow_ne_zero v hZ.ne_zero
  have hWw0 : W ^ w ≠ 0 := pow_ne_zero w hW.ne_zero
  have hVz0 : V ^ z ≠ 0 := pow_ne_zero z hV.ne_zero
  have hT0 : Z ^ v * W ^ w * V ^ z ≠ 0 :=
    mul_ne_zero (mul_ne_zero hZv0 hWw0) hVz0
  rw [show Y ^ u * Z ^ v * W ^ w * V ^ z =
      Y ^ u * (Z ^ v * W ^ w * V ^ z) by ring,
    polynomialMultiplicity_mul Y hY hYu0 hT0,
    multiplicity_pow_self_of_prime (prime_of_irreducible hY),
    multiplicity_P_three_pow hY hYM hZ hZM hW hWM hV hVM hYZ hYW hYV v w z,
    add_zero]

/-- 第二个素位在四素幂乘积中的重数。 -/
theorem multiplicity_second_four_pow
    {Y Z W V : F2Poly}
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hYV : Y ≠ V)
    (hZW : Z ≠ W) (hZV : Z ≠ V) (hWV : W ≠ V)
    (u v w z : ℕ) : multiplicity Z (Y ^ u * Z ^ v * W ^ w * V ^ z) = v := by
  have hEq : Y ^ u * Z ^ v * W ^ w * V ^ z =
      Z ^ v * Y ^ u * W ^ w * V ^ z := by ring
  rw [hEq]
  exact multiplicity_first_four_pow hZ hZM hY hYM hW hWM hV hVM
    (fun h => hYZ h.symm) hZW hZV v u w z

/-- 第三个素位在四素幂乘积中的重数。 -/
theorem multiplicity_third_four_pow
    {Y Z W V : F2Poly}
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hYV : Y ≠ V)
    (hZW : Z ≠ W) (hZV : Z ≠ V) (hWV : W ≠ V)
    (u v w z : ℕ) : multiplicity W (Y ^ u * Z ^ v * W ^ w * V ^ z) = w := by
  have hEq : Y ^ u * Z ^ v * W ^ w * V ^ z =
      W ^ w * Y ^ u * Z ^ v * V ^ z := by ring
  rw [hEq]
  exact multiplicity_first_four_pow hW hWM hY hYM hZ hZM hV hVM
    (fun h => hYW h.symm) (fun h => hZW h.symm) hWV w u v z

/-- 第四个素位在四素幂乘积中的重数。 -/
theorem multiplicity_fourth_four_pow
    {Y Z W V : F2Poly}
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hYV : Y ≠ V)
    (hZW : Z ≠ W) (hZV : Z ≠ V) (hWV : W ≠ V)
    (u v w z : ℕ) : multiplicity V (Y ^ u * Z ^ v * W ^ w * V ^ z) = z := by
  have hEq : Y ^ u * Z ^ v * W ^ w * V ^ z =
      V ^ z * Y ^ u * Z ^ v * W ^ w := by ring
  rw [hEq]
  exact multiplicity_first_four_pow hV hVM hY hYM hZ hZM hW hWM
    (fun h => hYV h.symm) (fun h => hZV h.symm) (fun h => hWV h.symm) z u v w


/-- 四个互异素幂的首一因子和完全分解为四个局部几何和。 -/
private theorem monicDivisorSum_four_pow
    {Y Z W V : F2Poly}
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hYV : Y ≠ V)
    (hZW : Z ≠ W) (hZV : Z ≠ V) (hWV : W ≠ V)
    (b c d e : ℕ)
    (hT0 : Y ^ b * Z ^ c * W ^ d * V ^ e ≠ 0) :
    monicDivisorSum (Y ^ b * Z ^ c * W ^ d * V ^ e) hT0 =
      geomSum Y b * geomSum Z c * geomSum W d * geomSum V e := by
  have hYb0 : Y ^ b ≠ 0 := pow_ne_zero b hY.ne_zero
  have hZc0 : Z ^ c ≠ 0 := pow_ne_zero c hZ.ne_zero
  have hWd0 : W ^ d ≠ 0 := pow_ne_zero d hW.ne_zero
  have hVe0 : V ^ e ≠ 0 := pow_ne_zero e hV.ne_zero
  have hZWV0 : Z ^ c * W ^ d * V ^ e ≠ 0 :=
    mul_ne_zero (mul_ne_zero hZc0 hWd0) hVe0
  have hWV0 : W ^ d * V ^ e ≠ 0 := mul_ne_zero hWd0 hVe0
  have hYcop : IsCoprime Y (Z ^ c * W ^ d * V ^ e) :=
    (prime_of_irreducible hY).coprime_iff_not_dvd.mpr
      (not_dvd_three_pow_of_ne hY hYM hZ hZM hW hWM hV hVM hYZ hYW hYV c d e)
  have hZcop : IsCoprime Z (W ^ d * V ^ e) :=
    (prime_of_irreducible hZ).coprime_iff_not_dvd.mpr
      (by
        intro hdvd
        rcases (prime_of_irreducible hZ).dvd_or_dvd hdvd with hWpow | hVpow
        · exact not_dvd_prime_pow_of_ne hZ hZM hW hWM hZW d hWpow
        · exact not_dvd_prime_pow_of_ne hZ hZM hV hVM hZV e hVpow)
  have hWcop : IsCoprime W V :=
    (prime_of_irreducible hW).coprime_iff_not_dvd.mpr
      (not_dvd_prime_of_ne hW hWM hV hVM hWV)
  have hEqT : Y ^ b * Z ^ c * W ^ d * V ^ e =
      Y ^ b * (Z ^ c * W ^ d * V ^ e) := by ring
  have hT0' : Y ^ b * (Z ^ c * W ^ d * V ^ e) ≠ 0 := fun hz =>
    hT0 (hEqT.trans hz)
  have hEqZW : Z ^ c * W ^ d * V ^ e = Z ^ c * (W ^ d * V ^ e) := by ring
  have hZWV0' : Z ^ c * (W ^ d * V ^ e) ≠ 0 := fun hz =>
    hZWV0 (hEqZW.trans hz)
  have hZsum : monicDivisorSum (Z ^ c * W ^ d * V ^ e) hZWV0 =
      geomSum Z c * (geomSum W d * geomSum V e) := by
    exact (monicDivisorSum_congr_poly hZWV0 hZWV0' hEqZW).trans (by
      rw [monicDivisorSum_primePow_mul hZ hZM c hWV0 hZcop,
        monicDivisorSum_primePow_mul hW hWM d hVe0 hWcop.pow_right,
        monicDivisorSum_primePow hV hVM e hVe0])
  have hsum' : monicDivisorSum (Y ^ b * (Z ^ c * W ^ d * V ^ e)) hT0' =
      geomSum Y b * geomSum Z c * geomSum W d * geomSum V e := by
    rw [monicDivisorSum_primePow_mul hY hYM b hZWV0 hYcop, hZsum]
    ring
  exact (monicDivisorSum_congr_poly hT0 hT0' hEqT).trans
    (hsum'.trans (by ring))

/-- 首素位的一般指数守恒：原指数等于另外四行在该素位的重数之和。 -/
theorem exponent_conservation_head_of_oddPerfect_five_pow
    {X Y Z W V : F2Poly} (a b c d e : ℕ)
    {hF : X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e) ≠ 0}
    (hPerfect : OddPerfectPolynomial
      (X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e)) hF)
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hYM : Y.Monic)
    (hZ : Irreducible Z) (hZM : Z.Monic)
    (hW : Irreducible W) (hWM : W.Monic)
    (hV : Irreducible V) (hVM : V.Monic)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hXW : X ≠ W) (hXV : X ≠ V)
    (hYZ : Y ≠ Z) (hYW : Y ≠ W) (hYV : Y ≠ V)
    (hZW : Z ≠ W) (hZV : Z ≠ V) (hWV : W ≠ V) :
    a = multiplicity X (geomSum Y b) + multiplicity X (geomSum Z c) +
      multiplicity X (geomSum W d) + multiplicity X (geomSum V e) := by
  have hXa0 : X ^ a ≠ 0 := pow_ne_zero a hX.ne_zero
  have hYb0 : Y ^ b ≠ 0 := pow_ne_zero b hY.ne_zero
  have hZc0 : Z ^ c ≠ 0 := pow_ne_zero c hZ.ne_zero
  have hWd0 : W ^ d ≠ 0 := pow_ne_zero d hW.ne_zero
  have hVe0 : V ^ e ≠ 0 := pow_ne_zero e hV.ne_zero
  have hT0 : Y ^ b * Z ^ c * W ^ d * V ^ e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hYb0 hZc0) hWd0) hVe0
  have hXTcop : IsCoprime X (Y ^ b * Z ^ c * W ^ d * V ^ e) :=
    (prime_of_irreducible hX).coprime_iff_not_dvd.mpr
      (not_dvd_four_pow_of_ne hX hXM hY hYM hZ hZM hW hWM hV hVM
        hXY hXZ hXW hXV b c d e)
  have hsum : monicDivisorSum (X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e)) hF =
      geomSum X a * (geomSum Y b * geomSum Z c * geomSum W d * geomSum V e) := by
    rw [monicDivisorSum_primePow_mul hX hXM a hT0 hXTcop,
      monicDivisorSum_four_pow hY hYM hZ hZM hW hWM hV hVM
        hYZ hYW hYV hZW hZV hWV b c d e hT0]
  have hperfect' :
      geomSum X a * (geomSum Y b * geomSum Z c * geomSum W d * geomSum V e) =
        X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e) := by
    rw [← hsum]
    exact hPerfect.perfect
  have hperfectR :
      geomSum X a * (geomSum Y b * (geomSum Z c * (geomSum W d * geomSum V e))) =
        X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e) := by
    calc
      geomSum X a * (geomSum Y b * (geomSum Z c * (geomSum W d * geomSum V e))) =
          geomSum X a * (geomSum Y b * geomSum Z c * geomSum W d * geomSum V e) := by ring
      _ = X ^ a * (Y ^ b * Z ^ c * W ^ d * V ^ e) := hperfect'
  have hGX0 : geomSum X a ≠ 0 := geomSum_ne_zero hX a
  have hGY0 : geomSum Y b ≠ 0 := geomSum_ne_zero hY b
  have hGZ0 : geomSum Z c ≠ 0 := geomSum_ne_zero hZ c
  have hGW0 : geomSum W d ≠ 0 := geomSum_ne_zero hW d
  have hGV0 : geomSum V e ≠ 0 := geomSum_ne_zero hV e
  have hGZWV0 : geomSum Z c * geomSum W d * geomSum V e ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGZ0 hGW0) hGV0
  have hGZW0 : geomSum Z c * geomSum W d ≠ 0 := mul_ne_zero hGZ0 hGW0
  have hGYZWV0 : geomSum Y b * geomSum Z c * geomSum W d * geomSum V e ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hGY0 hGZ0) hGW0) hGV0
  have hGZWV0' : geomSum Z c * (geomSum W d * geomSum V e) ≠ 0 :=
    mul_ne_zero hGZ0 (mul_ne_zero hGW0 hGV0)
  have hGYZWV0' : geomSum Y b * (geomSum Z c * (geomSum W d * geomSum V e)) ≠ 0 :=
    mul_ne_zero hGY0 hGZWV0'
  have hmult := congrArg (multiplicity X) hperfectR
  rw [polynomialMultiplicity_mul X hX hGX0 hGYZWV0',
    polynomialMultiplicity_mul X hX hGY0 hGZWV0',
    polynomialMultiplicity_mul X hX hGZ0 (mul_ne_zero hGW0 hGV0),
    polynomialMultiplicity_mul X hX hGW0 hGV0,
    multiplicity_head_five_pow hX hXM hY hYM hZ hZM hW hWM hV hVM
      hXY hXZ hXW hXV a b c d e,
    multiplicity_eq_zero_of_not_dvd (not_dvd_geomSum_self hX a)] at hmult
  exact hmult.symm.trans (by ring)

/-- 五素幂奇完全候选的五行局部 Euler 方程及二十个右侧指数。 -/
theorem exists_five_local_equations
    {P Q R S T : F2Poly} {a b c d e : ℕ}
    {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) ≠ 0}
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T) :
    ∃ b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3 a4 b4 c4 e4 a5 b5 c5 d5 : ℕ,
      geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1 ∧
      geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2 ∧
      geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3 ∧
      geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4 ∧
      geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5 := by
  obtain ⟨b1, c1, d1, e1, hEqP⟩ :=
    exists_geomSum_eq_four_pow_of_oddPerfect_five_pow
      (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) hPerfect
      hP hPM hQ hQM hR hRM hS hSM hT hTM
      hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST

  let GQ := Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e))
  have hFGQ : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GQ := by
    ring
  have hGQ0 : GQ ≠ 0 := fun hz => hF (hFGQ.trans hz)
  have hPerfectQ : OddPerfectPolynomial GQ hGQ0 := hPerfect.cast hFGQ
  obtain ⟨a2, c2, d2, e2, hEqQ⟩ :=
    exists_geomSum_eq_four_pow_of_oddPerfect_five_pow
      (2 * b) (2 * a) (2 * c) (2 * d) (2 * e) hPerfectQ
      hQ hQM hP hPM hR hRM hS hSM hT hTM
      (fun h => hPQ h.symm) hQR hQS hQT hPR hPS hPT hRS hRT hST

  let GR := R ^ (2 * c) * (P ^ (2 * a) * Q ^ (2 * b) * S ^ (2 * d) * T ^ (2 * e))
  have hFGR : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GR := by
    ring
  have hGR0 : GR ≠ 0 := fun hz => hF (hFGR.trans hz)
  have hPerfectR : OddPerfectPolynomial GR hGR0 := hPerfect.cast hFGR
  obtain ⟨a3, b3, d3, e3, hEqR⟩ :=
    exists_geomSum_eq_four_pow_of_oddPerfect_five_pow
      (2 * c) (2 * a) (2 * b) (2 * d) (2 * e) hPerfectR
      hR hRM hP hPM hQ hQM hS hSM hT hTM
      (fun h => hPR h.symm) (fun h => hQR h.symm) hRS hRT
      hPQ hPS hPT hQS hQT hST

  let GS := S ^ (2 * d) * (P ^ (2 * a) * Q ^ (2 * b) * R ^ (2 * c) * T ^ (2 * e))
  have hFGS : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GS := by
    ring
  have hGS0 : GS ≠ 0 := fun hz => hF (hFGS.trans hz)
  have hPerfectS : OddPerfectPolynomial GS hGS0 := hPerfect.cast hFGS
  obtain ⟨a4, b4, c4, e4, hEqS⟩ :=
    exists_geomSum_eq_four_pow_of_oddPerfect_five_pow
      (2 * d) (2 * a) (2 * b) (2 * c) (2 * e) hPerfectS
      hS hSM hP hPM hQ hQM hR hRM hT hTM
      (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm) hST
      hPQ hPR hPT hQR hQT hRT

  let GT := T ^ (2 * e) * (P ^ (2 * a) * Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))
  have hFGT : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GT := by
    ring
  have hGT0 : GT ≠ 0 := fun hz => hF (hFGT.trans hz)
  have hPerfectT : OddPerfectPolynomial GT hGT0 := hPerfect.cast hFGT
  obtain ⟨a5, b5, c5, d5, hEqT⟩ :=
    exists_geomSum_eq_four_pow_of_oddPerfect_five_pow
      (2 * e) (2 * a) (2 * b) (2 * c) (2 * d) hPerfectT
      hT hTM hP hPM hQ hQM hR hRM hS hSM
      (fun h => hPT h.symm) (fun h => hQT h.symm) (fun h => hRT h.symm)
      (fun h => hST h.symm) hPQ hPR hPS hQR hQS hRS

  exact ⟨b1, c1, d1, e1, a2, c2, d2, e2, a3, b3, d3, e3,
    a4, b4, c4, e4, a5, b5, c5, d5, hEqP, hEqQ, hEqR, hEqS, hEqT⟩

/-- 局部几何和等于四素幂时的次数方程。 -/
theorem geomSum_eq_four_pow_natDegree
    {X Y Z W V : F2Poly} {a u v w z : ℕ}
    (hX : Irreducible X) (hXM : X.Monic)
    (hY : Irreducible Y) (hZ : Irreducible Z)
    (hW : Irreducible W) (hV : Irreducible V)
    (hEq : geomSum X a = Y ^ u * Z ^ v * W ^ w * V ^ z) :
    a * X.natDegree =
      u * Y.natDegree + v * Z.natDegree + w * W.natDegree + z * V.natDegree := by
  have hY0 : Y ≠ 0 := hY.ne_zero
  have hZ0 : Z ≠ 0 := hZ.ne_zero
  have hW0 : W ≠ 0 := hW.ne_zero
  have hV0 : V ≠ 0 := hV.ne_zero
  have hYu0 : Y ^ u ≠ 0 := pow_ne_zero u hY0
  have hZv0 : Z ^ v ≠ 0 := pow_ne_zero v hZ0
  have hWw0 : W ^ w ≠ 0 := pow_ne_zero w hW0
  have hVz0 : V ^ z ≠ 0 := pow_ne_zero z hV0
  have hWV0 : W ^ w * V ^ z ≠ 0 := mul_ne_zero hWw0 hVz0
  have hZWV0 : Z ^ v * (W ^ w * V ^ z) ≠ 0 := mul_ne_zero hZv0 hWV0
  rw [← natDegree_geomSum hX hXM a, hEq,
    show Y ^ u * Z ^ v * W ^ w * V ^ z =
      Y ^ u * (Z ^ v * (W ^ w * V ^ z)) by ring,
    natDegree_mul hYu0 hZWV0, natDegree_mul hZv0 hWV0, natDegree_mul hWw0 hVz0,
    natDegree_pow, natDegree_pow, natDegree_pow, natDegree_pow]
  ring

/-- 五个基素位的指数守恒；每个原指数等于另外四行对应指数之和。 -/
theorem five_exponent_conservation_of_local_eq
    {P Q R S T : F2Poly} {a b c d e b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3
      a4 b4 c4 e4 a5 b5 c5 d5 : ℕ}
    {hF : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) ≠ 0}
    (hPerfect : OddPerfectPolynomial
      (P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e))) hF)
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hPQ : P ≠ Q) (hPR : P ≠ R) (hPS : P ≠ S) (hPT : P ≠ T)
    (hQR : Q ≠ R) (hQS : Q ≠ S) (hQT : Q ≠ T)
    (hRS : R ≠ S) (hRT : R ≠ T) (hST : S ≠ T)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) :
    (2 * a = a2 + a3 + a4 + a5) ∧
    (2 * b = b1 + b3 + b4 + b5) ∧
    (2 * c = c1 + c2 + c4 + c5) ∧
    (2 * d = d1 + d2 + d3 + d5) ∧
    (2 * e = e1 + e2 + e3 + e4) := by
  have hconsP := exponent_conservation_head_of_oddPerfect_five_pow
    (2 * a) (2 * b) (2 * c) (2 * d) (2 * e) hPerfect
    hP hPM hQ hQM hR hRM hS hSM hT hTM
    hPQ hPR hPS hPT hQR hQS hQT hRS hRT hST
  rw [hEqQ, hEqR, hEqS, hEqT,
    multiplicity_first_four_pow hP hPM hR hRM hS hSM hT hTM hPR hPS hPT a2 c2 d2 e2,
    multiplicity_first_four_pow hP hPM hQ hQM hS hSM hT hTM hPQ hPS hPT a3 b3 d3 e3,
    multiplicity_first_four_pow hP hPM hQ hQM hR hRM hT hTM hPQ hPR hPT a4 b4 c4 e4,
    multiplicity_first_four_pow hP hPM hQ hQM hR hRM hS hSM hPQ hPR hPS a5 b5 c5 d5] at hconsP

  let GQ := Q ^ (2 * b) * (P ^ (2 * a) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e))
  have hFGQ : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GQ := by
    ring
  have hGQ0 : GQ ≠ 0 := fun hz => hF (hFGQ.trans hz)
  have hPerfectQ : OddPerfectPolynomial GQ hGQ0 := hPerfect.cast hFGQ
  have hconsQ := exponent_conservation_head_of_oddPerfect_five_pow
    (2 * b) (2 * a) (2 * c) (2 * d) (2 * e) hPerfectQ
    hQ hQM hP hPM hR hRM hS hSM hT hTM
    (fun h => hPQ h.symm) hQR hQS hQT hPR hPS hPT hRS hRT hST
  rw [hEqP, hEqR, hEqS, hEqT,
    multiplicity_first_four_pow hQ hQM hR hRM hS hSM hT hTM hQR hQS hQT b1 c1 d1 e1,
    multiplicity_second_four_pow hP hPM hQ hQM hS hSM hT hTM
      hPQ hPS hPT hQS hQT hST a3 b3 d3 e3,
    multiplicity_second_four_pow hP hPM hQ hQM hR hRM hT hTM
      hPQ hPR hPT hQR hQT hRT a4 b4 c4 e4,
    multiplicity_second_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS a5 b5 c5 d5] at hconsQ

  let GR := R ^ (2 * c) * (P ^ (2 * a) * Q ^ (2 * b) * S ^ (2 * d) * T ^ (2 * e))
  have hFGR : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GR := by
    ring
  have hGR0 : GR ≠ 0 := fun hz => hF (hFGR.trans hz)
  have hPerfectR : OddPerfectPolynomial GR hGR0 := hPerfect.cast hFGR
  have hconsR := exponent_conservation_head_of_oddPerfect_five_pow
    (2 * c) (2 * a) (2 * b) (2 * d) (2 * e) hPerfectR
    hR hRM hP hPM hQ hQM hS hSM hT hTM
    (fun h => hPR h.symm) (fun h => hQR h.symm) hRS hRT
    hPQ hPS hPT hQS hQT hST
  rw [hEqP, hEqQ, hEqS, hEqT,
    multiplicity_second_four_pow hQ hQM hR hRM hS hSM hT hTM
      hQR hQS hQT hRS hRT hST b1 c1 d1 e1,
    multiplicity_second_four_pow hP hPM hR hRM hS hSM hT hTM
      hPR hPS hPT hRS hRT hST a2 c2 d2 e2,
    multiplicity_third_four_pow hP hPM hQ hQM hR hRM hT hTM
      hPQ hPR hPT hQR hQT hRT a4 b4 c4 e4,
    multiplicity_third_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS a5 b5 c5 d5] at hconsR

  let GS := S ^ (2 * d) * (P ^ (2 * a) * Q ^ (2 * b) * R ^ (2 * c) * T ^ (2 * e))
  have hFGS : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GS := by
    ring
  have hGS0 : GS ≠ 0 := fun hz => hF (hFGS.trans hz)
  have hPerfectS : OddPerfectPolynomial GS hGS0 := hPerfect.cast hFGS
  have hconsS := exponent_conservation_head_of_oddPerfect_five_pow
    (2 * d) (2 * a) (2 * b) (2 * c) (2 * e) hPerfectS
    hS hSM hP hPM hQ hQM hR hRM hT hTM
    (fun h => hPS h.symm) (fun h => hQS h.symm) (fun h => hRS h.symm) hST
    hPQ hPR hPT hQR hQT hRT
  rw [hEqP, hEqQ, hEqR, hEqT,
    multiplicity_third_four_pow hQ hQM hR hRM hS hSM hT hTM
      hQR hQS hQT hRS hRT hST b1 c1 d1 e1,
    multiplicity_third_four_pow hP hPM hR hRM hS hSM hT hTM
      hPR hPS hPT hRS hRT hST a2 c2 d2 e2,
    multiplicity_third_four_pow hP hPM hQ hQM hS hSM hT hTM
      hPQ hPS hPT hQS hQT hST a3 b3 d3 e3,
    multiplicity_fourth_four_pow hP hPM hQ hQM hR hRM hS hSM
      hPQ hPR hPS hQR hQS hRS a5 b5 c5 d5] at hconsS

  let GT := T ^ (2 * e) * (P ^ (2 * a) * Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d))
  have hFGT : P ^ (2 * a) * (Q ^ (2 * b) * R ^ (2 * c) * S ^ (2 * d) * T ^ (2 * e)) = GT := by
    ring
  have hGT0 : GT ≠ 0 := fun hz => hF (hFGT.trans hz)
  have hPerfectT : OddPerfectPolynomial GT hGT0 := hPerfect.cast hFGT
  have hconsT := exponent_conservation_head_of_oddPerfect_five_pow
    (2 * e) (2 * a) (2 * b) (2 * c) (2 * d) hPerfectT
    hT hTM hP hPM hQ hQM hR hRM hS hSM
    (fun h => hPT h.symm) (fun h => hQT h.symm) (fun h => hRT h.symm)
    (fun h => hST h.symm) hPQ hPR hPS hQR hQS hRS
  rw [hEqP, hEqQ, hEqR, hEqS,
    multiplicity_fourth_four_pow hQ hQM hR hRM hS hSM hT hTM
      hQR hQS hQT hRS hRT hST b1 c1 d1 e1,
    multiplicity_fourth_four_pow hP hPM hR hRM hS hSM hT hTM
      hPR hPS hPT hRS hRT hST a2 c2 d2 e2,
    multiplicity_fourth_four_pow hP hPM hQ hQM hS hSM hT hTM
      hPQ hPS hPT hQS hQT hST a3 b3 d3 e3,
    multiplicity_fourth_four_pow hP hPM hQ hQM hR hRM hT hTM
      hPQ hPR hPT hQR hQT hRT a4 b4 c4 e4] at hconsT

  exact ⟨hconsP, hconsQ, hconsR, hconsS, hconsT⟩

/-- 五行局部方程对应的五个次数恒等式。 -/
theorem five_natDegree_equations_of_local_eq
    {P Q R S T : F2Poly} {a b c d e b1 c1 d1 e1 a2 c2 d2 e2 a3 b3 d3 e3
      a4 b4 c4 e4 a5 b5 c5 d5 : ℕ}
    (hP : Irreducible P) (hPM : P.Monic)
    (hQ : Irreducible Q) (hQM : Q.Monic)
    (hR : Irreducible R) (hRM : R.Monic)
    (hS : Irreducible S) (hSM : S.Monic)
    (hT : Irreducible T) (hTM : T.Monic)
    (hEqP : geomSum P (2 * a) = Q ^ b1 * R ^ c1 * S ^ d1 * T ^ e1)
    (hEqQ : geomSum Q (2 * b) = P ^ a2 * R ^ c2 * S ^ d2 * T ^ e2)
    (hEqR : geomSum R (2 * c) = P ^ a3 * Q ^ b3 * S ^ d3 * T ^ e3)
    (hEqS : geomSum S (2 * d) = P ^ a4 * Q ^ b4 * R ^ c4 * T ^ e4)
    (hEqT : geomSum T (2 * e) = P ^ a5 * Q ^ b5 * R ^ c5 * S ^ d5) :
    (2 * a * P.natDegree =
      b1 * Q.natDegree + c1 * R.natDegree + d1 * S.natDegree + e1 * T.natDegree) ∧
    (2 * b * Q.natDegree =
      a2 * P.natDegree + c2 * R.natDegree + d2 * S.natDegree + e2 * T.natDegree) ∧
    (2 * c * R.natDegree =
      a3 * P.natDegree + b3 * Q.natDegree + d3 * S.natDegree + e3 * T.natDegree) ∧
    (2 * d * S.natDegree =
      a4 * P.natDegree + b4 * Q.natDegree + c4 * R.natDegree + e4 * T.natDegree) ∧
    (2 * e * T.natDegree =
      a5 * P.natDegree + b5 * Q.natDegree + c5 * R.natDegree + d5 * S.natDegree) := by
  exact ⟨geomSum_eq_four_pow_natDegree hP hPM hQ hR hS hT hEqP,
    geomSum_eq_four_pow_natDegree hQ hQM hP hR hS hT hEqQ,
    geomSum_eq_four_pow_natDegree hR hRM hP hQ hS hT hEqR,
    geomSum_eq_four_pow_natDegree hS hSM hP hQ hR hT hEqS,
    geomSum_eq_four_pow_natDegree hT hTM hP hQ hR hS hEqT⟩

end

end FormalDerivativeSylvester
