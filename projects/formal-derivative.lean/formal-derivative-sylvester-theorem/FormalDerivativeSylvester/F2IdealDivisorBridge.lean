import FormalDerivativeSylvester.FivePrimeLowerBound
import FormalDerivativeSylvester.FunctionFieldContract

/-!
# `𝔽₂[T]` 中理想因子与首一多项式因子的对应

主理想环中的理想整除等价于反向包含。每个非零理想由其唯一的首一规范生成元
决定，因此 `(F)` 的理想因子恰好对应 `F` 的首一因子。这里显式处理 `F ≠ 0`，
并把除数和沿等价关系归约为通常的首一因子和。
-/

namespace FormalDerivativeSylvester

open Ideal Polynomial

noncomputable section

/-- 主理想环中 `(D) ∣ (F)` 与 `D ∣ F` 完全一致。 -/
theorem f2_span_singleton_dvd_span_singleton_iff (D F : F2Poly) :
    Ideal.span {D} ∣ Ideal.span {F} ↔ D ∣ F := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_span_singleton]

/-- 由首一因子 `D` 得到理想因子 `(D)`。 -/
def f2MonicDivisorToIdealDivisor {F : F2Poly} (_hF0 : F ≠ 0)
    (D : MonicDivisor F) :
    {J : Ideal F2Poly // J ∣ Ideal.span {F}} :=
  ⟨Ideal.span {D.1}, by
    rw [f2_span_singleton_dvd_span_singleton_iff]
    exact D.2.2⟩

/-- 规范生成元是首一的；零理想的生成元为零，故排除 `J = ⊥`。 -/
theorem f2PolynomialIdealRepresentatives_monic {J : Ideal F2Poly} (hJ0 : J ≠ ⊥) :
    (f2PolynomialIdealRepresentatives.repr J).Monic := by
  apply Polynomial.monic_normalize
  intro hgen0
  apply hJ0
  rw [← Ideal.span_singleton_generator J, hgen0]
  simp

/-- 取理想因子 `J` 的规范生成元 `ρ J`，得到首一因子。 -/
def f2IdealDivisorToMonicDivisor {F : F2Poly} (hF0 : F ≠ 0)
    (J : {J : Ideal F2Poly // J ∣ Ideal.span {F}}) : MonicDivisor F :=
  let G := f2PolynomialIdealRepresentatives.repr J.1
  have hJ0 : J.1 ≠ ⊥ := by
    intro hJ
    have hle : Ideal.span {F} ≤ J.1 := Ideal.dvd_iff_le.mp J.2
    rw [hJ] at hle
    exact hF0 (Ideal.span_singleton_eq_bot.mp (le_bot_iff.mp hle))
  have hGmonic : G.Monic := f2PolynomialIdealRepresentatives_monic hJ0
  have hGF : G ∣ F := by
    have hle : Ideal.span {F} ≤ J.1 := Ideal.dvd_iff_le.mp J.2
    have hFmem : F ∈ J.1 := hle (Ideal.mem_span_singleton.mpr (dvd_refl F))
    rw [← Ideal.span_singleton_generator J.1] at hFmem
    have hgenF : Submodule.IsPrincipal.generator J.1 ∣ F :=
      Ideal.mem_span_singleton.mp hFmem
    exact (normalize_associated (Submodule.IsPrincipal.generator J.1)).dvd.trans hgenF
  ⟨G, hGmonic, hGF⟩

/-- 理想因子的规范生成元生成原理想。 -/
theorem f2PolynomialIdealRepresentatives_span_repr (J : Ideal F2Poly) :
    Ideal.span {f2PolynomialIdealRepresentatives.repr J} = J := by
  exact (Ideal.span_singleton_eq_span_singleton.mpr
    (Associated.symm (associated_normalize
      (Submodule.IsPrincipal.generator J)))).trans
    (Ideal.span_singleton_generator J)

/-- `(normalize g) = (g)`。 -/
theorem f2_span_normalize_generator (J : Ideal F2Poly) :
    Ideal.span {normalize (Submodule.IsPrincipal.generator J)} = J :=
  f2PolynomialIdealRepresentatives_span_repr J

/-- 规范生成元相同的两个理想相同。 -/
theorem f2Ideal_eq_of_repr_eq {J K : Ideal F2Poly}
    (h : f2PolynomialIdealRepresentatives.repr J =
      f2PolynomialIdealRepresentatives.repr K) : J = K := by
  rw [← f2PolynomialIdealRepresentatives_span_repr J,
    ← f2PolynomialIdealRepresentatives_span_repr K, h]

/-- 首一因子映射到理想并取规范生成元后回到原多项式。 -/
@[simp]
theorem f2IdealRepresentatives_repr_span_monic {D : F2Poly} (hD : D.Monic) :
    f2PolynomialIdealRepresentatives.repr (Ideal.span {D}) = D := by
  unfold f2PolynomialIdealRepresentatives
  dsimp only
  let g := Submodule.IsPrincipal.generator (Ideal.span {D})
  have hgen : Associated g D :=
    Ideal.span_singleton_eq_span_singleton.mp (Ideal.span_singleton_generator (Ideal.span {D}))
  exact Associated.eq_of_normalized ((normalize_associated g).trans hgen)
    (normalize_idem g) hD.normalize_eq_self

/-- 等价的左逆：理想化后取规范首一生成元。 -/
theorem f2MonicDivisorToIdealDivisor_left_inv {F : F2Poly} (hF0 : F ≠ 0)
    (D : MonicDivisor F) :
    f2IdealDivisorToMonicDivisor hF0 (f2MonicDivisorToIdealDivisor hF0 D) = D := by
  apply Subtype.ext
  exact f2IdealRepresentatives_repr_span_monic D.2.1

/-- 等价的右逆：取规范生成元生成的理想。 -/
theorem f2MonicDivisorToIdealDivisor_right_inv {F : F2Poly} (hF0 : F ≠ 0)
    (J : {J : Ideal F2Poly // J ∣ Ideal.span {F}}) :
    f2MonicDivisorToIdealDivisor hF0 (f2IdealDivisorToMonicDivisor hF0 J) = J := by
  apply Subtype.ext
  exact f2PolynomialIdealRepresentatives_span_repr J.1

/-- 首一因子与 `(F)` 的理想因子之间的等价。 -/
def f2MonicDivisorEquivIdealDivisor {F : F2Poly} (hF0 : F ≠ 0) :
    MonicDivisor F ≃ {J : Ideal F2Poly // J ∣ Ideal.span {F}} where
  toFun := f2MonicDivisorToIdealDivisor hF0
  invFun := f2IdealDivisorToMonicDivisor hF0
  left_inv := f2MonicDivisorToIdealDivisor_left_inv hF0
  right_inv := f2MonicDivisorToIdealDivisor_right_inv hF0

/-- 理想非零等价于其规范代表非零。 -/
theorem f2_span_ne_bot_of_ne_zero {F : F2Poly} (hF0 : F ≠ 0) :
    Ideal.span {F} ≠ ⊥ := by
  exact fun h => hF0 (Ideal.span_singleton_eq_bot.mp h)

/-- 理想代表元除数和等于首一因子和。 -/
theorem idealRepresentativeDivisorSum_f2_span_eq_monicDivisorSum
    {F : F2Poly} (hF0 : F ≠ 0) :
    idealRepresentativeDivisorSum f2PolynomialIdealRepresentatives
      (Ideal.span {F}) (f2_span_ne_bot_of_ne_zero hF0) =
      monicDivisorSum F hF0 := by
  let e := f2MonicDivisorEquivIdealDivisor hF0
  letI := idealDivisorFintype (R := F2Poly) (Ideal.span {F})
    (f2_span_ne_bot_of_ne_zero hF0)
  letI := monicDivisorFintype F hF0
  unfold idealRepresentativeDivisorSum monicDivisorSum
  exact Fintype.sum_equiv e.symm
    (fun J : {J : Ideal F2Poly // J ∣ Ideal.span {F}} =>
      f2PolynomialIdealRepresentatives.repr J.1)
    (fun D : MonicDivisor F => D.1) (by
      intro J
      rfl)

/-- 求和归约的显式 `hI0` 版本，便于直接对接一般理想合同。 -/
theorem idealRepresentativeDivisorSum_f2_span_eq_monicDivisorSum_of_ne_bot
    {F : F2Poly} (hF0 : F ≠ 0) (hI0 : Ideal.span {F} ≠ ⊥) :
    idealRepresentativeDivisorSum f2PolynomialIdealRepresentatives
      (Ideal.span {F}) hI0 = monicDivisorSum F hF0 := by
  exact idealRepresentativeDivisorSum_f2_span_eq_monicDivisorSum hF0

/-- 从理想完全性到首一多项式完全性的结构对应。 -/
theorem oddPerfectPolynomial_of_isRepresentativeOddPerfectIdeal
    {F : F2Poly} (hF0 : F ≠ 0) (hI0 : Ideal.span {F} ≠ ⊥)
    (hFmonic : F.Monic) (hFnconst : F.natDegree ≠ 0)
    (hperfect : IsRepresentativeOddPerfectIdeal f2PolynomialIdealRepresentatives
      f2ExcludedLinearPlaces (Ideal.span {F}) hI0) :
    OddPerfectPolynomial F hF0 := by
  refine ⟨hFmonic, hFnconst, ?_,
    (idealOddAwayFrom_f2LinearPlaces_iff F).mp hperfect.2.1⟩
  rw [← idealRepresentativeDivisorSum_f2_span_eq_monicDivisorSum_of_ne_bot hF0 hI0]
  exact hperfect.2.2.trans (f2IdealRepresentatives_repr_span_monic hFmonic)

/-- 从首一多项式完全性到理想完全性的结构对应。 -/
theorem isRepresentativeOddPerfectIdeal_of_oddPerfectPolynomial
    {F : F2Poly} (hF0 : F ≠ 0) (hI0 : Ideal.span {F} ≠ ⊥)
    (hperfect : OddPerfectPolynomial F hF0) :
    IsRepresentativeOddPerfectIdeal f2PolynomialIdealRepresentatives
      f2ExcludedLinearPlaces (Ideal.span {F}) hI0 := by
  have hFtop : Ideal.span {F} ≠ ⊤ := by
    intro htop
    have hunit : IsUnit F := Ideal.span_singleton_eq_top.mp htop
    exact Polynomial.not_isUnit_of_natDegree_pos F
      (Nat.pos_of_ne_zero hperfect.nonconstant) hunit
  refine ⟨hFtop, (idealOddAwayFrom_f2LinearPlaces_iff F).mpr hperfect.odd, ?_⟩
  rw [idealRepresentativeDivisorSum_f2_span_eq_monicDivisorSum_of_ne_bot hF0 hI0,
    hperfect.perfect, f2IdealRepresentatives_repr_span_monic hperfect.monic]

/-- 固定 `F` 的首一性与非常数性后，两种奇完全概念等价。 -/
theorem isRepresentativeOddPerfectIdeal_f2_span_iff_oddPerfectPolynomial
    {F : F2Poly} (hF0 : F ≠ 0) (hI0 : Ideal.span {F} ≠ ⊥)
    (hFmonic : F.Monic) (hFnconst : F.natDegree ≠ 0) :
    IsRepresentativeOddPerfectIdeal f2PolynomialIdealRepresentatives
      f2ExcludedLinearPlaces (Ideal.span {F}) hI0 ↔
      OddPerfectPolynomial F hF0 :=
  ⟨oddPerfectPolynomial_of_isRepresentativeOddPerfectIdeal hF0 hI0 hFmonic hFnconst,
    isRepresentativeOddPerfectIdeal_of_oddPerfectPolynomial hF0 hI0⟩

/-- 理想形式的五素因子下界：把主理想 `(F)` 的支撑计数交回多项式支撑。 -/
theorem representativeOddPerfectIdeal_card_primeSupport_ge_five
    {F : F2Poly} (hF0 : F ≠ 0) (hI0 : Ideal.span {F} ≠ ⊥)
    (hFmonic : F.Monic) (hFnconst : F.natDegree ≠ 0)
    (hperfect : IsRepresentativeOddPerfectIdeal f2PolynomialIdealRepresentatives
      f2ExcludedLinearPlaces (Ideal.span {F}) hI0) :
    5 ≤ (primeSupport F).card := by
  exact oddPerfect_card_primeSupport_ge_five hF0
    (oddPerfectPolynomial_of_isRepresentativeOddPerfectIdeal
      hF0 hI0 hFmonic hFnconst hperfect)

end

end FormalDerivativeSylvester
