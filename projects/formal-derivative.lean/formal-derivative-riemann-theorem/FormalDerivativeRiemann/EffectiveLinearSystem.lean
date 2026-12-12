import FormalDerivativeElementary.FunctionField.TrueRiemannRoch
import FormalDerivativeRiemann.FunctionFieldFullConstants
import FormalDerivativeRiemann.EffectiveEuler

/-!
# 位置 ζ 系数按线性系计数

形式导数确定的系数是固定次数有效除子总数。这里在每个主除子轨道内
对非零截面计数；真实次数的乘积公式保持 n，完整常数域决定每个纤维恰有 q−1 个元素。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FormalDerivative FunctionField
open scoped Polynomial RatFunc

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

/-- 非零函数给出同一真实主除子当且仅当相差一个底域单位。 -/
theorem trueDivisor_eq_iff_unit_mul (hfull : FullConstantField F K)
    {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    trueDivisorFinsupp F K x = trueDivisorFinsupp F K y ↔
      ∃ c : Fˣ, algebraMap F K (c : F) * y = x := by
  constructor
  · intro h
    have hz : x / y ≠ 0 := div_ne_zero hx hy
    have hd : trueDivisorFinsupp F K (x / y) = 0 := by
      have hmul := trueDivisorFinsupp_mul F K hz hy
      rw [div_mul_cancel₀ _ hy, h] at hmul
      exact add_right_cancel (hmul.symm.trans (zero_add _).symm)
    obtain ⟨c, hc⟩ := eq_algebraMap_F_of_mem_twoChartH0 F K hfull
      (mem_twoChartH0_of_trueDivisor_eq_zero F K hz hd)
    have hcn : c ≠ 0 := fun he => hz (hc.symm.trans (he ▸ map_zero _))
    exact ⟨Units.mk0 c hcn, (eq_div_iff hy).mp hc⟩
  · rintro ⟨c, rfl⟩
    have hc := (map_ne_zero_iff _ (algebraMap F K).injective).mpr c.ne_zero
    rw [trueDivisorFinsupp_mul F K hc hy, trueDivisorFinsupp_const F K c.ne_zero, zero_add]

theorem trueDivisor_eq_zero_at_duplicate {x : K} (P : Place F K)
    (hp : truePlaceDegree F K P = 0) : trueDivisorFinsupp F K x P = 0 := by
  rcases P with P | Q
  · rw [truePlaceDegree_inl] at hp
    have := placeDegree_pos F K P
    omega
  · rw [trueDivisorFinsupp_inr]
    by_contra h
    have hm := infinityPartFinsupp_mem_primesOver F K h
    rw [truePlaceDegree_inr, ite_eq_left hm] at hp
    have := infinityDegree_pos_of_overZero F K Q hm
    omega

/-- 全部与 D 线性等价的 n 次真实有效除子。D 本身无需有效。 -/
def effectiveLinearSystem (D : Place F K →₀ ℤ) (n : ℕ) :
    Set (TrueEffectiveDivisorsOfDegree F K n) :=
  {E | ∃ x : K, x ≠ 0 ∧ D + trueDivisorFinsupp F K x = E.1}

variable {n : ℕ} {D : Place F K →₀ ℤ}

/-- 非零截面产生真实有效除子。 -/
noncomputable def trueSectionDivisor
    (hD : ∀ P, truePlaceDegree F K P = 0 → D P = 0) (hd : trueDegreeOf F K D = n)
    (x : {x : trueRiemannRochSpace F K D // x ≠ 0}) :
    effectiveLinearSystem F K D n := by
  have hx : x.1.1 ≠ 0 := fun he => x.2 (Subtype.ext he)
  refine ⟨⟨D + trueDivisorFinsupp F K x.1.1, ⟨?_, ?_⟩, ?_⟩, x.1.1, hx, rfl⟩
  · exact (mem_trueRiemannRochSpace_iff F K hx).mp x.1.2
  · intro P hp
    rw [Finsupp.add_apply, hD P hp, trueDivisor_eq_zero_at_duplicate F K P hp, add_zero]
  · rw [trueDegreeOf_add, trueDegreeOf_trueDivisorFinsupp F K hx, hd, add_zero]

/-- 给定一个有效代表 E，任取代表函数 f，所有截面恰为 c f（c ∈ Fˣ）。 -/
noncomputable def trueSectionFiberEquiv (hfull : FullConstantField F K)
    (hD : ∀ P, truePlaceDegree F K P = 0 → D P = 0) (hd : trueDegreeOf F K D = n)
    (E : effectiveLinearSystem F K D n) :
    Fˣ ≃ {x // trueSectionDivisor F K hD hd x = E} := by
  classical
  let f := Classical.choose E.2
  have hf : f ≠ 0 := (Classical.choose_spec E.2).1
  have he : D + trueDivisorFinsupp F K f = E.1.1 := (Classical.choose_spec E.2).2
  have hscaled (c : Fˣ) : algebraMap F K (c : F) * f ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff _ (algebraMap F K).injective).mpr c.ne_zero) hf
  have he' (c : Fˣ) : D + trueDivisorFinsupp F K (algebraMap F K (c : F) * f) = E.1.1 := by
    rw [(trueDivisor_eq_iff_unit_mul F K hfull (hscaled c) hf).mpr ⟨c, rfl⟩, he]
  have hmem (c : Fˣ) : algebraMap F K (c : F) * f ∈ trueRiemannRochSpace F K D := by
    apply (mem_trueRiemannRochSpace_iff F K (hscaled c)).mpr
    intro P
    rw [← Finsupp.add_apply, he']
    exact E.1.2.1.1 P
  let t : Fˣ → {x // trueSectionDivisor F K hD hd x = E} := fun c =>
    ⟨⟨⟨_, hmem c⟩, fun h => hscaled c (congrArg Subtype.val h)⟩,
      Subtype.ext (Subtype.ext (he' c))⟩
  refine Equiv.ofBijective t ⟨?_, ?_⟩
  · intro c d heq
    have hmul : algebraMap F K (c : F) * f = algebraMap F K (d : F) * f :=
      congrArg (fun u => u.1.1.1) heq
    exact Units.ext ((algebraMap F K).injective (mul_right_cancel₀ hf hmul))
  · intro x
    have hx : x.1.1.1 ≠ 0 := fun h => x.1.2 (Subtype.ext h)
    have heq : D + trueDivisorFinsupp F K x.1.1.1 = E.1.1 :=
      congrArg (fun u => u.1.1) x.2
    obtain ⟨c, hc⟩ := (trueDivisor_eq_iff_unit_mul F K hfull hx hf).mp
      (add_left_cancel (heq.trans he.symm))
    exact ⟨c, Subtype.ext (Subtype.ext (Subtype.ext hc))⟩

/-- 非零截面的分解，不预设截面空间有限维。 -/
noncomputable def trueSectionEquiv (hfull : FullConstantField F K)
    (hD : ∀ P, truePlaceDegree F K P = 0 → D P = 0) (hd : trueDegreeOf F K D = n) :
    (effectiveLinearSystem F K D n × Fˣ) ≃
      {x : trueRiemannRochSpace F K D // x ≠ 0} :=
  (Equiv.sigmaEquivProd (effectiveLinearSystem F K D n) Fˣ).symm.trans
    ((Equiv.sigmaCongrRight (trueSectionFiberEquiv F K hfull hD hd)).trans
      (Equiv.sigmaFiberEquiv (trueSectionDivisor F K hD hd)))

/-- 固定次数有效除子有限，且各纤维有限，所以截面空间有限。 -/
theorem finite_trueSections (hfull : FullConstantField F K)
    (hD : ∀ P, truePlaceDegree F K P = 0 → D P = 0) (hd : trueDegreeOf F K D = n) :
    Finite (trueRiemannRochSpace F K D) := by
  classical
  let _ : Finite {x : trueRiemannRochSpace F K D // x ≠ 0} :=
    Finite.of_equiv _ (trueSectionEquiv F K hfull hD hd)
  exact Finite.of_equiv _ (Equiv.optionSubtypeNe (0 : trueRiemannRochSpace F K D))

/-- 线性系中不同有效除子的精确个数，含空线性系。 -/
theorem card_effectiveLinearSystem (hfull : FullConstantField F K)
    (hD : ∀ P, truePlaceDegree F K P = 0 → D P = 0) (hd : trueDegreeOf F K D = n) :
    Nat.card (effectiveLinearSystem F K D n) =
      (Fintype.card F ^ Module.finrank F (trueRiemannRochSpace F K D) - 1) /
        (Fintype.card F - 1) := by
  classical
  let _ := Fintype.ofFinite (effectiveLinearSystem F K D n)
  let _ := finite_trueSections F K hfull hD hd
  let _ := Fintype.ofFinite (trueRiemannRochSpace F K D)
  have h := Fintype.card_congr (trueSectionEquiv F K hfull hD hd)
  rw [Fintype.card_prod, Fintype.card_units, Fintype.card_subtype_compl (· = 0),
    Fintype.card_subtype_eq,
    Module.card_eq_pow_finrank (K := F) (V := ↥(trueRiemannRochSpace F K D))] at h
  rw [Nat.card_eq_fintype_card, ← h, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt Fintype.one_lt_card)]

/-- 固定次数上的线性等价，允许用任意非零函数平移。 -/
def effectiveClassSetoid (n : ℕ) : Setoid (TrueEffectiveDivisorsOfDegree F K n) where
  r D E := ∃ x : K, x ≠ 0 ∧ D.1 + trueDivisorFinsupp F K x = E.1
  iseqv := by
    have hone : trueDivisorFinsupp F K (1 : K) = 0 := by
      simpa only [map_one] using trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
    refine ⟨fun D => ⟨1, one_ne_zero, by rw [hone, add_zero]⟩, ?_, ?_⟩
    · rintro D E ⟨x, hx, he⟩
      refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
      rw [← he, add_assoc, ← trueDivisorFinsupp_mul F K hx (inv_ne_zero hx),
        mul_inv_cancel₀ hx, hone, add_zero]
    · rintro D E G ⟨x, hx, he⟩ ⟨y, hy, hg⟩
      refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
      rw [trueDivisorFinsupp_mul F K hx hy, ← add_assoc, he, hg]

/-- 只取含有效代表的类；低次时未必等于全体次数 n 的除子类。 -/
abbrev TrueEffectiveClass (n : ℕ) := Quotient (effectiveClassSetoid F K n)

noncomputable instance fintypeTrueEffectiveClass (n : ℕ) :
    Fintype (TrueEffectiveClass F K n) := by
  let _ : Finite (TrueEffectiveClass F K n) :=
    Finite.of_surjective (Quotient.mk (effectiveClassSetoid F K n)) Quotient.mk_surjective
  exact Fintype.ofFinite _

/-- 同一类的任意代表 D 都给出投影的同一个纤维。 -/
noncomputable def effectiveClassFiberEquiv (c : TrueEffectiveClass F K n)
    (D : TrueEffectiveDivisorsOfDegree F K n)
    (hD : Quotient.mk (effectiveClassSetoid F K n) D = c) :
    {E // Quotient.mk (effectiveClassSetoid F K n) E = c} ≃
      effectiveLinearSystem F K D.1 n := by
  refine Equiv.subtypeEquivRight fun E => ?_
  exact ⟨fun he => Quotient.exact (hD.trans he.symm),
    fun he => (Quotient.sound (s := effectiveClassSetoid F K n) he).symm.trans hD⟩

/-- 不需要所有次数 n 的类均有效：对有有效代表的类求和已经给出完整 ζ 系数。 -/
theorem coeff_placeZetaSer_eq_sum_effectiveClasses (hfull : FullConstantField F K) (n : ℕ) :
    PowerSeries.coeff n (placeZetaSer F K) =
      ((∑ c : TrueEffectiveClass F K n,
        (Fintype.card F ^ Module.finrank F (trueRiemannRochSpace F K c.out.1) - 1) /
          (Fintype.card F - 1) : ℕ) : ℂ) := by
  classical
  let π := Quotient.mk (effectiveClassSetoid F K n)
  rw [coeff_placeZetaSer_eq_card_trueEffectiveDivisors]
  congr 1
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv π).symm, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (effectiveClassFiberEquiv F K c c.out c.out_eq)]
  exact card_effectiveLinearSystem F K hfull c.out.2.1.2 c.out.2.2

end FormalDerivativeRiemann.GeneralFunctionField
