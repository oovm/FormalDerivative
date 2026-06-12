import FormalDerivativeElementary.SquarefreePairs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.QuotientRing

/-!
# 局部无平方因子对计数：ℤ、数域整数环与 ℤ[i]

这里只提供可直接应用的例子和 `h ∈ P \ P²`、`h ∈ P²` 的分类推论。
-/

namespace FormalDerivativeElementary

open IsDedekindDomain HeightOneSpectrum Ideal
open scoped NumberField

attribute [local instance] Classical.propDecidable

section General

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]

/-- 若 `h ∉ P²`，坏类 `0` 与 `-h` 不重合。`h ∈ P` 是该分类的保留条件。 -/
theorem zero_ne_neg_mk_of_mem_not_mem_sq
    (v : HeightOneSpectrum R) {h : R} (_hP : h ∈ v.asIdeal) (hP2 : h ∉ v.asIdeal ^ 2) :
    (0 : R ⧸ v.asIdeal ^ 2) ≠ -Ideal.Quotient.mk _ h := by
  intro heq
  exact hP2 ((zero_eq_neg_mk_iff_mem_sq v h).mp heq)

/-- 若 `h ∈ P²`，坏类 `0` 与 `-h` 重合。 -/
theorem zero_eq_neg_mk_of_mem_sq
    (v : HeightOneSpectrum R) {h : R} (hP2 : h ∈ v.asIdeal ^ 2) :
    (0 : R ⧸ v.asIdeal ^ 2) = -Ideal.Quotient.mk _ h :=
  (zero_eq_neg_mk_iff_mem_sq v h).mpr hP2

/-- 若 `h ∈ P \ P²`，两个坏类不同，局部好类数为 `Q² - 2`。 -/
theorem card_squarefreePairLocal_eq_sq_sub_two_of_mem_not_mem_sq
    (v : HeightOneSpectrum R) {h : R} (_hP : h ∈ v.asIdeal) (hP2 : h ∉ v.asIdeal ^ 2) :
    Nat.card (SquarefreePairLocal v.asIdeal h) = Nat.card (R ⧸ v.asIdeal) ^ 2 - 2 := by
  rw [card_squarefreePairLocal_eq, ite_eq_right hP2]

/-- 若 `h ∈ P²`，两个坏类重合，局部好类数为 `Q² - 1`。 -/
theorem card_squarefreePairLocal_eq_sq_sub_one_of_mem_sq
    (v : HeightOneSpectrum R) {h : R} (hP2 : h ∈ v.asIdeal ^ 2) :
    Nat.card (SquarefreePairLocal v.asIdeal h) = Nat.card (R ⧸ v.asIdeal) ^ 2 - 1 := by
  rw [card_squarefreePairLocal_eq, ite_eq_left hP2]

/-- 已知好类总数为二，且 `x,y` 是两个不同的好类，则它们给出全部好类。 -/
theorem squarefreePairLocal_eq_pair_of_card_two
    (v : HeightOneSpectrum R) {h : R}
    (x y : R ⧸ v.asIdeal ^ 2)
    (hx : x ≠ 0 ∧ x + Ideal.Quotient.mk _ h ≠ 0)
    (hy : y ≠ 0 ∧ y + Ideal.Quotient.mk _ h ≠ 0)
    (hxy : x ≠ y)
    (hcard : Nat.card (SquarefreePairLocal v.asIdeal h) = 2) :
    ∀ a : SquarefreePairLocal v.asIdeal h, a.1 = x ∨ a.1 = y := by
  haveI : Finite (SquarefreePairLocal v.asIdeal h) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  haveI : Fintype (SquarefreePairLocal v.asIdeal h) := Fintype.ofFinite _
  let f : Fin 2 → SquarefreePairLocal v.asIdeal h :=
    ![⟨x, hx⟩, ⟨y, hy⟩]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hxy (congrArg Subtype.val hij)).elim
    · exact (hxy (congrArg Subtype.val hij.symm)).elim
    · rfl
  have hcard' : Fintype.card (SquarefreePairLocal v.asIdeal h) = 2 := by
    rw [Fintype.card_eq_nat_card, hcard]
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [hcard']⟩).2
  intro a
  obtain ⟨i, rfl⟩ := hsurj a
  fin_cases i <;> simp [f]

end General

section Integers

/-- 素理想 `(2) : Ideal ℤ`。 -/
noncomputable def intTwoSpectrum : HeightOneSpectrum ℤ :=
  HeightOneSpectrum.ofPrime <|
    Ideal.prime_of_isPrime (by simp)
      ((Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two)

@[simp]
theorem intTwoSpectrum_asIdeal : intTwoSpectrum.asIdeal = Ideal.span {(2 : ℤ)} := rfl

theorem two_mem_intTwoSpectrum : (2 : ℤ) ∈ intTwoSpectrum.asIdeal := by
  exact Ideal.mem_span_singleton.mpr (dvd_refl 2)

theorem one_not_mem_intTwoSpectrum_sq : (1 : ℤ) ∉ intTwoSpectrum.asIdeal ^ 2 := by
  rw [intTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
  omega

theorem two_not_mem_intTwoSpectrum_sq : (2 : ℤ) ∉ intTwoSpectrum.asIdeal ^ 2 := by
  rw [intTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
  omega

/-- `ℤ/(2)` 有两个剩余类。 -/
theorem natCard_quotient_intTwo : Nat.card (ℤ ⧸ intTwoSpectrum.asIdeal) = 2 := by
  rw [intTwoSpectrum_asIdeal]
  exact Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv |>.trans (Nat.card_zmod 2)

/-- `1` 甚至不属于 `(2)`；这里只需它不属于 `(2)²`。 -/
theorem one_not_mem_intTwoSpectrum : (1 : ℤ) ∉ intTwoSpectrum.asIdeal := by
  intro h
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h
  omega

/-- `Q = 2`，且 `1 ∉ (2)²`，故局部好类数为 `2² - 2 = 2`。 -/
theorem int_card_squarefreePairLocal_two_one :
    Nat.card (SquarefreePairLocal intTwoSpectrum.asIdeal 1) = 2 := by
  rw [card_squarefreePairLocal_eq, natCard_quotient_intTwo,
    ite_eq_right one_not_mem_intTwoSpectrum_sq]
  norm_num

/-- 具体的 `h = 2 ∈ (2) \ (2)²` 情形，公式同样给出 `2`。 -/
theorem int_card_squarefreePairLocal_two_two :
    Nat.card (SquarefreePairLocal intTwoSpectrum.asIdeal 2) = 2 := by
  rw [card_squarefreePairLocal_eq_sq_sub_two_of_mem_not_mem_sq
    intTwoSpectrum two_mem_intTwoSpectrum two_not_mem_intTwoSpectrum_sq,
    natCard_quotient_intTwo]
  norm_num

/-- 删除 `h∉P²` 条件的整数对照：`h=4∈(2)²` 时两个禁类重合，
`Z/4` 中好类有 `3` 个而非 `2` 个。 -/
theorem int_card_squarefreePairLocal_two_four :
    Nat.card (SquarefreePairLocal intTwoSpectrum.asIdeal 4) = 3 := by
  have h4 : (4 : ℤ) ∈ intTwoSpectrum.asIdeal ^ 2 := by
    rw [intTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩
  rw [card_squarefreePairLocal_eq_sq_sub_one_of_mem_sq intTwoSpectrum h4,
    natCard_quotient_intTwo]
  norm_num

theorem intTwoSpectrum_sq_eq_span_four :
    intTwoSpectrum.asIdeal ^ 2 = Ideal.span {(4 : ℤ)} := by
  rw [intTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
  norm_num

/-- `ℤ/(2)²` 与 `ZMod 4` 的环同构。 -/
noncomputable def intQuotientTwoSqEquivZModFour :
    ℤ ⧸ intTwoSpectrum.asIdeal ^ 2 ≃+* ZMod 4 :=
  (Ideal.quotEquivOfEq intTwoSpectrum_sq_eq_span_four).trans
    (Int.quotientSpanNatEquivZMod 4)

@[simp] theorem intQuotientTwoSqEquivZModFour_mk (z : ℤ) :
    intQuotientTwoSqEquivZModFour (Ideal.Quotient.mk _ z) = (z : ZMod 4) := by
  rfl

/-- `h=1` 时，`ZMod 4` 中恰好 `1,2` 满足 `a≠0` 且 `a+1≠0`。 -/
theorem int_zmodFour_good_one_iff (a : ZMod 4) :
    a ≠ 0 ∧ a + 1 ≠ 0 ↔ a = 1 ∨ a = 2 := by
  decide +revert

/-- `h=4≡0 mod 4` 时，`ZMod 4` 中恰好 `1,2,3` 满足条件。 -/
theorem int_zmodFour_good_four_iff (a : ZMod 4) :
    a ≠ 0 ∧ a + 4 ≠ 0 ↔ a = 1 ∨ a = 2 ∨ a = 3 := by
  decide +revert

/-- **整数站独立枚举：** 商环中每个满足 `h=1` 条件的类，
经显式同构后只能是 `1` 或 `2`。 -/
theorem int_squarefreePairLocal_one_coe_eq_one_or_two
    (a : SquarefreePairLocal intTwoSpectrum.asIdeal 1) :
    intQuotientTwoSqEquivZModFour a.1 = 1 ∨
      intQuotientTwoSqEquivZModFour a.1 = 2 := by
  apply (int_zmodFour_good_one_iff (intQuotientTwoSqEquivZModFour a.1)).mp
  constructor
  · intro hz
    apply a.2.1
    exact intQuotientTwoSqEquivZModFour.injective
      (hz.trans (map_zero intQuotientTwoSqEquivZModFour).symm)
  · have hmap : intQuotientTwoSqEquivZModFour
        (a.1 + Ideal.Quotient.mk _ 1) =
        intQuotientTwoSqEquivZModFour a.1 + 1 := by
      exact map_add intQuotientTwoSqEquivZModFour a.1 (Ideal.Quotient.mk _ 1)
    intro hz
    apply a.2.2
    exact intQuotientTwoSqEquivZModFour.injective (by rw [hmap]; exact hz)

/-- `h=4` 时每个允许类经同构后只能是 `1,2,3`。 -/
theorem int_squarefreePairLocal_four_coe_eq_one_or_two_or_three
    (a : SquarefreePairLocal intTwoSpectrum.asIdeal 4) :
    intQuotientTwoSqEquivZModFour a.1 = 1 ∨
      intQuotientTwoSqEquivZModFour a.1 = 2 ∨
        intQuotientTwoSqEquivZModFour a.1 = 3 := by
  apply (int_zmodFour_good_four_iff (intQuotientTwoSqEquivZModFour a.1)).mp
  constructor
  · intro hz
    apply a.2.1
    exact intQuotientTwoSqEquivZModFour.injective
      (hz.trans (map_zero intQuotientTwoSqEquivZModFour).symm)
  · have hmap : intQuotientTwoSqEquivZModFour
        (a.1 + Ideal.Quotient.mk _ 4) =
        intQuotientTwoSqEquivZModFour a.1 + 4 := by
      rw [map_add]
      change _ + intQuotientTwoSqEquivZModFour (Ideal.Quotient.mk _ (4 : ℤ)) = _
      rw [intQuotientTwoSqEquivZModFour_mk]
      norm_num
    intro hz
    apply a.2.2
    exact intQuotientTwoSqEquivZModFour.injective (by rw [hmap]; exact hz)

/-- 若强行沿用“两个坏类不同”的 `Q²-2` 公式，`h=4` 会得到错误的 `2`。 -/
theorem int_card_squarefreePairLocal_two_four_ne_two :
    Nat.card (SquarefreePairLocal intTwoSpectrum.asIdeal 4) ≠ 2 := by
  rw [int_card_squarefreePairLocal_two_four]
  norm_num

end Integers

section NumberField

/-- 任意数域的整数环自动满足 Dedekind 与有限商条件；这是公式的直接特化。 -/
theorem numberField_card_squarefreePairLocal_eq (K : Type*) [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (h : 𝓞 K) :
    Nat.card (SquarefreePairLocal v.asIdeal h) =
      Nat.card (𝓞 K ⧸ v.asIdeal) ^ 2 - if h ∈ v.asIdeal ^ 2 then 1 else 2 :=
  card_squarefreePairLocal_eq v h

/-- 任意数域整数环上，有限互异素位集合的完整 CRT 乘积公式。 -/
theorem numberField_card_squarefreePairWindow_eq (K : Type*) [Field K] [NumberField K]
    {ι : Type*} (s : Finset ι) (P : ι → HeightOneSpectrum (𝓞 K)) (h : 𝓞 K)
    (hP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ≠ P j) :
    Nat.card (SquarefreePairWindow s P h) =
      ∏ i ∈ s, (Nat.card (𝓞 K ⧸ (P i).asIdeal) ^ 2 -
        if h ∈ (P i).asIdeal ^ 2 then 1 else 2) :=
  card_squarefreePairWindow s P h hP

end NumberField

section GaussianIntegers

/-- 高斯整数的坐标线性等价于 `ℤ × ℤ`。 -/
def gaussianIntLinearEquivIntProd : GaussianInt ≃ₗ[ℤ] ℤ × ℤ where
  toFun z := (z.re, z.im)
  invFun z := ⟨z.1, z.2⟩
  map_add' z w := by ext <;> simp
  map_smul' n z := by ext <;> simp
  left_inv z := by ext <;> rfl
  right_inv z := by simp

instance gaussianInt_moduleFinite : Module.Finite ℤ GaussianInt :=
  Module.Finite.equiv gaussianIntLinearEquivIntProd.symm

instance gaussianInt_hasFiniteQuotients : Ring.HasFiniteQuotients GaussianInt :=
  Ring.HasFiniteQuotients.of_module_finite ℤ GaussianInt

/-- `1 + i` 作为高斯整数。 -/
def gaussianOneAddI : GaussianInt := ⟨1, 1⟩

theorem gaussianOneAddI_ne_zero : gaussianOneAddI ≠ 0 := by
  intro h
  have := congrArg Zsqrtd.re h
  simp [gaussianOneAddI] at this

/-- 高斯整数中的虚数单位 `i=⟨0,1⟩`。 -/
def gaussianImaginaryI : GaussianInt := ⟨0, 1⟩

/-- `1+i` 的坐标形式。 -/
theorem gaussianOneAddI_eq_one_add_I :
    gaussianOneAddI = 1 + gaussianImaginaryI := by
  ext <;> simp [gaussianOneAddI, gaussianImaginaryI]

/-- 范数为 `2` 推出 `1 + i` 不可约。 -/
theorem gaussian_irreducible_one_add_i : Irreducible gaussianOneAddI := by
  rw [irreducible_iff]
  constructor
  · intro hu
    have hn := Zsqrtd.norm_eq_one_iff.mpr hu
    norm_num [gaussianOneAddI, Zsqrtd.norm] at hn
  · intro a b hab
    have hnorm : a.norm.natAbs * b.norm.natAbs = 2 := by
      rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hab]
      norm_num [gaussianOneAddI, Zsqrtd.norm]
    have hdvd : a.norm.natAbs ∣ 2 := ⟨b.norm.natAbs, hnorm.symm⟩
    rcases Nat.prime_two.eq_one_or_self_of_dvd a.norm.natAbs hdvd with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · have hb : b.norm.natAbs = 1 := by
        rw [ha] at hnorm
        norm_num at hnorm
        omega
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb)

/-- 欧几里得整环中不可约元为素元。 -/
theorem gaussian_prime_one_add_i : Prime gaussianOneAddI :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp gaussian_irreducible_one_add_i

/-- 理想 `(1 + i)` 是素理想。 -/
theorem gaussian_prime_ideal_one_add_i : Prime (Ideal.span {gaussianOneAddI}) :=
  Ideal.prime_of_isPrime (Ideal.span_singleton_eq_bot.not.mpr gaussianOneAddI_ne_zero)
    ((Ideal.span_singleton_prime gaussianOneAddI_ne_zero).mpr gaussian_prime_one_add_i)

/-- 高斯整数上的素位 `(1 + i)`。 -/
noncomputable def gaussianTwoSpectrum : HeightOneSpectrum GaussianInt :=
  HeightOneSpectrum.ofPrime gaussian_prime_ideal_one_add_i

@[simp]
theorem gaussianTwoSpectrum_asIdeal :
    gaussianTwoSpectrum.asIdeal = Ideal.span {gaussianOneAddI} := rfl

/-- 模 `(1 + i)` 的剩余类由 `a + bi ↦ a + b (mod 2)` 给出。 -/
def gaussianModTwoHom : GaussianInt →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by decide⟩

theorem gaussianModTwoHom_surjective : Function.Surjective gaussianModTwoHom := by
  intro x
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
  exact ⟨(n : GaussianInt), by simp [gaussianModTwoHom]⟩

theorem gaussianModTwoHom_one_add_i : gaussianModTwoHom gaussianOneAddI = 0 := by
  simp [gaussianModTwoHom, gaussianOneAddI]
  decide

/-- 显式商环同构 `ℤ[i]/(1+i) ≅ ZMod 2`。 -/
noncomputable def gaussianQuotientOneAddIEquivZModTwo :
    GaussianInt ⧸ gaussianTwoSpectrum.asIdeal ≃+* ZMod 2 := by
  have hle : gaussianTwoSpectrum.asIdeal ≤ RingHom.ker gaussianModTwoHom := by
    rw [gaussianTwoSpectrum_asIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact gaussianModTwoHom_one_add_i
  have hker_ne_top : RingHom.ker gaussianModTwoHom ≠ ⊤ := by
    intro h
    have : gaussianModTwoHom 1 = 0 := RingHom.mem_ker.mp (h.symm ▸ Submodule.mem_top)
    simp at this
  have heq : gaussianTwoSpectrum.asIdeal = RingHom.ker gaussianModTwoHom :=
    gaussianTwoSpectrum.isMaximal.eq_of_le hker_ne_top hle
  rw [heq]
  exact RingHom.quotientKerEquivOfSurjective (f := gaussianModTwoHom)
    gaussianModTwoHom_surjective

/-- `Q = 2`。 -/
theorem natCard_quotient_gaussianTwoSpectrum :
    Nat.card (GaussianInt ⧸ gaussianTwoSpectrum.asIdeal) = 2 :=
  (Nat.card_congr gaussianQuotientOneAddIEquivZModTwo.toEquiv).trans (Nat.card_zmod 2)

/-- `1 ∉ (1+i)²`，因为 `(1+i)² = 2i`，而 `2i` 不可能整除 `1`。 -/
theorem one_not_mem_gaussianTwoSpectrum_sq :
    (1 : GaussianInt) ∉ gaussianTwoSpectrum.asIdeal ^ 2 := by
  rw [gaussianTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
  intro h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
  obtain ⟨a, b⟩ := z
  have hre := congrArg Zsqrtd.re hz
  have him := congrArg Zsqrtd.im hz
  simp [gaussianOneAddI, pow_two] at hre him
  omega

/-- `Q = 2` 且 `1 ∉ P²`，故高斯例子的局部好类数也是 `2`。 -/
theorem gaussian_card_squarefreePairLocal_two_one :
    Nat.card (SquarefreePairLocal gaussianTwoSpectrum.asIdeal 1) = 2 := by
  rw [card_squarefreePairLocal_eq, natCard_quotient_gaussianTwoSpectrum,
    ite_eq_right one_not_mem_gaussianTwoSpectrum_sq]
  norm_num

/-- `1+i ∈ (1+i)`。 -/
theorem gaussianOneAddI_mem_spectrum : gaussianOneAddI ∈ gaussianTwoSpectrum.asIdeal := by
  rw [gaussianTwoSpectrum_asIdeal]
  exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩

/-- `1+i ∉ (1+i)²`；否则约去一个 `1+i` 就会迫使它成为单位。 -/
theorem gaussianOneAddI_not_mem_spectrum_sq :
    gaussianOneAddI ∉ gaussianTwoSpectrum.asIdeal ^ 2 := by
  rw [gaussianTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
  intro h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
  have hzero : gaussianOneAddI * (gaussianOneAddI * z - 1) = 0 := by
    calc
      gaussianOneAddI * (gaussianOneAddI * z - 1) =
          gaussianOneAddI ^ 2 * z - gaussianOneAddI := by ring
      _ = 0 := by rw [← hz]; ring
  have hone : gaussianOneAddI * z - 1 = 0 :=
    (mul_eq_zero.mp hzero).resolve_left gaussianOneAddI_ne_zero
  have hprod : gaussianOneAddI * z = 1 := sub_eq_zero.mp hone
  exact gaussian_prime_one_add_i.not_isUnit
    (isUnit_iff_dvd_one.mpr ⟨z, hprod.symm⟩)

/-- 商环 `ℤ[i]/(1+i)²` 的投影。 -/
noncomputable def gaussianModOneAddISq : GaussianInt →+*
    GaussianInt ⧸ gaussianTwoSpectrum.asIdeal ^ 2 :=
  Ideal.Quotient.mk _

/-- `i∉(1+i)²`：否则取范数会要求 `4∣1`。 -/
theorem gaussian_i_not_mem_spectrum_sq :
    gaussianImaginaryI ∉ gaussianTwoSpectrum.asIdeal ^ 2 := by
  rw [gaussianTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
  intro h
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
  have hn := congrArg Zsqrtd.norm hz
  rw [Zsqrtd.norm_mul] at hn
  norm_num [gaussianOneAddI, gaussianImaginaryI, Zsqrtd.norm, pow_succ] at hn
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0] at hz
    have him := congrArg Zsqrtd.im hz
    simp [gaussianImaginaryI] at him
  have hpos : 0 < Zsqrtd.norm z := GaussianInt.norm_pos.mpr hz_ne
  simp only [Zsqrtd.norm] at hpos
  omega

/-- `1+i` 与 `i` 的差为 `1`，故它们模 `P²` 不同。 -/
theorem gaussian_oneAddI_sub_i_not_mem_sq :
    gaussianOneAddI - gaussianImaginaryI ∉ gaussianTwoSpectrum.asIdeal ^ 2 := by
  have heq : gaussianOneAddI - gaussianImaginaryI = 1 := by
    rw [gaussianOneAddI_eq_one_add_I]
    ring
  rw [heq]
  exact one_not_mem_gaussianTwoSpectrum_sq

/-- `i` 是 `h=1` 的好类：`i≠0`，且 `i+1=1+i≠0`。 -/
theorem gaussian_i_mod_sq_good :
    gaussianModOneAddISq gaussianImaginaryI ≠ 0 ∧
      gaussianModOneAddISq gaussianImaginaryI + gaussianModOneAddISq 1 ≠ 0 := by
  constructor
  · exact Ideal.Quotient.eq_zero_iff_mem.not.mpr gaussian_i_not_mem_spectrum_sq
  · have heq : gaussianModOneAddISq gaussianImaginaryI + gaussianModOneAddISq 1 =
        gaussianModOneAddISq gaussianOneAddI := by
      rw [← gaussianModOneAddISq.map_add, add_comm,
        gaussianOneAddI_eq_one_add_I]
    rw [heq]
    exact Ideal.Quotient.eq_zero_iff_mem.not.mpr gaussianOneAddI_not_mem_spectrum_sq

/-- `1+i` 是 `h=1` 的好类：它非零，且加 `1` 后为 `2+i`，不被 `(1+i)²` 整除。 -/
theorem gaussian_oneAddI_mod_sq_good :
    gaussianModOneAddISq gaussianOneAddI ≠ 0 ∧
      gaussianModOneAddISq gaussianOneAddI + gaussianModOneAddISq 1 ≠ 0 := by
  constructor
  · exact Ideal.Quotient.eq_zero_iff_mem.not.mpr gaussianOneAddI_not_mem_spectrum_sq
  · have hnot : gaussianOneAddI + 1 ∉ gaussianTwoSpectrum.asIdeal ^ 2 := by
      rw [gaussianTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
      intro h
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp h
      have hn := congrArg Zsqrtd.norm hz
      rw [Zsqrtd.norm_mul] at hn
      norm_num [gaussianOneAddI, Zsqrtd.norm, pow_succ] at hn
      have hz_ne : z ≠ 0 := by
        intro hz0
        rw [hz0] at hz
        have hre := congrArg Zsqrtd.re hz
        simp [gaussianOneAddI] at hre
      have hpos : 0 < Zsqrtd.norm z := GaussianInt.norm_pos.mpr hz_ne
      simp only [Zsqrtd.norm] at hpos
      omega
    have heq : gaussianModOneAddISq gaussianOneAddI + gaussianModOneAddISq 1 =
        gaussianModOneAddISq (gaussianOneAddI + 1) :=
      (gaussianModOneAddISq.map_add _ _).symm
    rw [heq]
    exact Ideal.Quotient.eq_zero_iff_mem.not.mpr hnot

/-- 两个候选类 `i`、`1+i` 不同。 -/
theorem gaussian_i_mod_sq_ne_oneAddI_mod_sq :
    gaussianModOneAddISq gaussianImaginaryI ≠ gaussianModOneAddISq gaussianOneAddI := by
  intro h
  exact gaussian_oneAddI_sub_i_not_mem_sq (Ideal.Quotient.eq.mp h.symm)

/-- **独立枚举：** `h=1` 时全部局部好类恰好是 `i` 与 `1+i`。 -/
theorem gaussian_squarefreePairLocal_one_eq_i_or_oneAddI :
    ∀ a : SquarefreePairLocal gaussianTwoSpectrum.asIdeal 1,
      a.1 = gaussianModOneAddISq gaussianImaginaryI ∨
        a.1 = gaussianModOneAddISq gaussianOneAddI :=
  squarefreePairLocal_eq_pair_of_card_two gaussianTwoSpectrum
    (gaussianModOneAddISq gaussianImaginaryI)
    (gaussianModOneAddISq gaussianOneAddI)
    gaussian_i_mod_sq_good gaussian_oneAddI_mod_sq_good
    gaussian_i_mod_sq_ne_oneAddI_mod_sq gaussian_card_squarefreePairLocal_two_one

/-- `(1+i)² ∈ (1+i)²`。 -/
theorem gaussianOneAddI_sq_mem_spectrum_sq :
    gaussianOneAddI ^ 2 ∈ gaussianTwoSpectrum.asIdeal ^ 2 := by
  rw [gaussianTwoSpectrum_asIdeal, Ideal.span_singleton_pow]
  exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩

/-- `h=1+i∈P\P²`：两个坏类不同，好类有 `2` 个。 -/
theorem gaussian_card_squarefreePairLocal_oneAddI :
    Nat.card (SquarefreePairLocal gaussianTwoSpectrum.asIdeal gaussianOneAddI) = 2 := by
  rw [card_squarefreePairLocal_eq_sq_sub_two_of_mem_not_mem_sq
    gaussianTwoSpectrum gaussianOneAddI_mem_spectrum
    gaussianOneAddI_not_mem_spectrum_sq, natCard_quotient_gaussianTwoSpectrum]
  norm_num

/-- `h=(1+i)²∈P²`：两个坏类重合，好类有 `3` 个。 -/
theorem gaussian_card_squarefreePairLocal_oneAddI_sq :
    Nat.card (SquarefreePairLocal gaussianTwoSpectrum.asIdeal (gaussianOneAddI ^ 2)) = 3 := by
  rw [card_squarefreePairLocal_eq_sq_sub_one_of_mem_sq
    gaussianTwoSpectrum gaussianOneAddI_sq_mem_spectrum_sq,
    natCard_quotient_gaussianTwoSpectrum]
  norm_num

end GaussianIntegers

end FormalDerivativeElementary
