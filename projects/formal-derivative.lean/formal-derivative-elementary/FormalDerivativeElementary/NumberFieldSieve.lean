import FormalDerivativeElementary.SquarefreePairDensity
import Mathlib.NumberTheory.NumberField.Basic

/-!
# 数域整数环的坐标方盒与固定理想计数

固定 `𝓞_K` 的整基，把计数区域定义为各坐标位于 `[0,N)` 的元素。
本文件只建立区域基数和理想 `(2)` 的显式坐标上界；不证明一般理想的
完整周期主项、素位范数尾和或数域自然密度。
-/

namespace FormalDerivativeElementary

open NumberField Module

noncomputable section

attribute [local instance] Classical.propDecidable

variable (K : Type*) [Field K] [NumberField K]

/-- `𝓞_K` 的固定整基。 -/
noncomputable def numberFieldBasis := RingOfIntegers.basis K

/-- 整基指数的个数，即 `[𝓞_K:ℤ]`。 -/
noncomputable def numberFieldRank (K : Type*) [Field K] [NumberField K] : ℕ :=
  Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K))

/-- 各坐标均在 `[0,N)` 中的整数向量。 -/
def numberFieldCoordinateVectors (N : ℕ) :
    Finset (Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Ico (0 : ℤ) N)

/-- 坐标向量对应的整数环元素。 -/
def numberFieldOfCoordinates
    (c : Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) : 𝓞 K :=
  (numberFieldBasis K).equivFun.symm c

/-- 坐标方盒：整基各坐标均在 `[0,N)`。 -/
def numberFieldCoordinateBox (N : ℕ) : Finset (𝓞 K) :=
  (numberFieldCoordinateVectors K N).image (numberFieldOfCoordinates K)

theorem numberFieldOfCoordinates_injective :
    Function.Injective (numberFieldOfCoordinates K) :=
  (numberFieldBasis K).equivFun.symm.injective

/-- 坐标方盒的基数恰为 `N^r`。 -/
theorem card_numberFieldCoordinateBox (N : ℕ) :
    (numberFieldCoordinateBox K N).card = N ^ numberFieldRank K := by
  rw [numberFieldCoordinateBox, Finset.card_image_of_injective _
    (numberFieldOfCoordinates_injective K), numberFieldCoordinateVectors,
    Fintype.card_piFinset]
  have hcardIco (N : ℕ) : (Finset.Ico (0 : ℤ) N).card = N := by
    simp
  simp only [hcardIco]
  rw [Finset.prod_const, numberFieldRank]
  rfl

/-- 区间 `[0,N)` 中偶数坐标组成的有限集合。 -/
def numberFieldEvenCoordinates (N : ℕ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) N).filter (fun c => 2 ∣ c)

/-- 非负偶数 `2k < N` 与 `k < (N+1)/2` 的一一对应。 -/
theorem numberFieldEvenCoordinates_eq_image_range (N : ℕ) :
    numberFieldEvenCoordinates N =
      (Finset.range ((N + 1) / 2)).image (fun k : ℕ => (2 * k : ℤ)) := by
  ext c
  simp only [numberFieldEvenCoordinates, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hc0, hcN⟩, ⟨k, hk⟩⟩
    have hk0 : 0 ≤ k := by omega
    lift k to ℕ using hk0
    refine ⟨k, ?_, ?_⟩
    · omega
    · exact_mod_cast hk.symm
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨by omega, by omega⟩, ⟨k, by ring⟩⟩

/-- `[0,N)` 中恰有 `(N+1)/2` 个偶数。 -/
theorem card_numberFieldEvenCoordinates (N : ℕ) :
    (numberFieldEvenCoordinates N).card = (N + 1) / 2 := by
  rw [numberFieldEvenCoordinates_eq_image_range,
    Finset.card_image_of_injective _ (fun a b h => by
      norm_cast at h
      omega),
    Finset.card_range]

/-- 所有坐标均为偶数的向量。 -/
def numberFieldEvenCoordinateVectors (N : ℕ) :
    Finset (Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) :=
  Fintype.piFinset (fun _ => numberFieldEvenCoordinates N)

/-- 坐标方盒中属于理想 `(2)` 的元素。 -/
def numberFieldTwoIdealBox (N : ℕ) : Finset (𝓞 K) :=
  (numberFieldCoordinateBox K N).filter
    (fun x => x ∈ Ideal.span {(2 : 𝓞 K)})

/-- `(2)` 中元素的每个整基坐标都是偶数。 -/
theorem numberFieldTwoIdeal_coordinate_dvd {x : 𝓞 K}
    (hx : x ∈ Ideal.span {(2 : 𝓞 K)})
    (i : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (2 : ℤ) ∣ (numberFieldBasis K).equivFun x i := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy, show (2 : 𝓞 K) * y = (2 : ℤ) • y by simp, map_smul]
  exact ⟨(numberFieldBasis K).equivFun y i, by simp⟩

/-- 理想 `(2)` 的方盒计数不超过偶数坐标向量的数量。 -/
theorem card_numberFieldTwoIdealBox_le_evenVectors (N : ℕ) :
    (numberFieldTwoIdealBox K N).card ≤
      (numberFieldEvenCoordinateVectors K N).card := by
  let e := (numberFieldBasis K).equivFun
  have himage : (numberFieldTwoIdealBox K N).card =
      ((numberFieldTwoIdealBox K N).image e).card := by
    rw [Finset.card_image_of_injective _ e.injective]
  rw [himage]
  apply Finset.card_le_card
  intro c hc
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
  have hxbox := (Finset.mem_filter.mp hx).1
  have hxideal := (Finset.mem_filter.mp hx).2
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxbox
  have hvcoord : v ∈ Fintype.piFinset (fun _ => Finset.Ico (0 : ℤ) N) := by
    simpa only [numberFieldCoordinateVectors] using hv
  have hev : e (numberFieldOfCoordinates K v) = v :=
    (numberFieldBasis K).equivFun.apply_symm_apply v
  rw [hev, numberFieldEvenCoordinateVectors, Fintype.mem_piFinset]
  rw [Fintype.mem_piFinset] at hvcoord
  intro i
  have hvi := hvcoord i
  have hdvd := numberFieldTwoIdeal_coordinate_dvd K hxideal i
  rw [hev] at hdvd
  exact Finset.mem_filter.mpr ⟨hvi, hdvd⟩

/-- 偶数坐标向量数的显式乘积公式。 -/
theorem card_numberFieldEvenCoordinateVectors (N : ℕ) :
    (numberFieldEvenCoordinateVectors K N).card =
      ∏ _i : Free.ChooseBasisIndex ℤ (𝓞 K), (numberFieldEvenCoordinates N).card := by
  exact Fintype.card_piFinset _

/-- 偶数坐标向量数的幂形式。 -/
theorem card_numberFieldEvenCoordinateVectors_eq_pow (N : ℕ) :
    (numberFieldEvenCoordinateVectors K N).card = ((N + 1) / 2) ^ numberFieldRank K := by
  rw [card_numberFieldEvenCoordinateVectors]
  simp only [card_numberFieldEvenCoordinates]
  rw [Finset.prod_const, numberFieldRank]
  rfl

/-- **固定理想 `(2)` 的坐标方盒格点估计。** -/
theorem card_numberFieldTwoIdealBox_le (N : ℕ) :
    (numberFieldTwoIdealBox K N).card ≤
      ∏ _i : Free.ChooseBasisIndex ℤ (𝓞 K), (numberFieldEvenCoordinates N).card := by
  exact (card_numberFieldTwoIdealBox_le_evenVectors K N).trans
    (le_of_eq (card_numberFieldEvenCoordinateVectors K N))

/-- 幂形式的 `(2)`-方盒上界。 -/
theorem card_numberFieldTwoIdealBox_le_pow (N : ℕ) :
    (numberFieldTwoIdealBox K N).card ≤ ((N + 1) / 2) ^ numberFieldRank K := by
  rw [← card_numberFieldEvenCoordinateVectors_eq_pow K N]
  exact card_numberFieldTwoIdealBox_le_evenVectors K N

/-- `(2)` 的理想范数为 `2^r`。 -/
theorem numberField_absNorm_two :
    Ideal.absNorm (Ideal.span {(2 : 𝓞 K)}) = 2 ^ numberFieldRank K := by
  rw [show (Ideal.span {(2 : 𝓞 K)}) = Ideal.span {((2 : ℕ) : 𝓞 K)} by norm_num,
    Ideal.absNorm_span_natCast, numberFieldRank]
  congr 1
  exact Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 K)

/-- 归一化后的 `(2)`-方盒计数上界；这只是上界，不是理想密度定理。 -/
theorem numberFieldTwoIdealBox_ratio_le (N : ℕ) (hN : 0 < N) :
    ((numberFieldTwoIdealBox K N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
      (1 / 2 + 1 / (2 * (N : ℝ))) ^ numberFieldRank K := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : ((numberFieldTwoIdealBox K N).card : ℝ) ≤
      (((N + 1) / 2 : ℕ) : ℝ) ^ numberFieldRank K := by
    exact_mod_cast card_numberFieldTwoIdealBox_le_pow K N
  have hdiv : (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / 2 := by
    simpa using Nat.cast_div_le (m := N + 1) (n := 2) (α := ℝ)
  have hbase : (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) ≤
      1 / 2 + 1 / (2 * (N : ℝ)) := by
    calc
      (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ) ≤ (((N + 1 : ℕ) : ℝ) / 2) / (N : ℝ) := by
        exact div_le_div_of_nonneg_right hdiv hNreal.le
      _ = 1 / 2 + 1 / (2 * (N : ℝ)) := by
        push_cast
        field_simp
  calc
    ((numberFieldTwoIdealBox K N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
        (((N + 1) / 2 : ℕ) : ℝ) ^ numberFieldRank K / (N : ℝ) ^ numberFieldRank K := by
      gcongr
    _ = ((((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ)) ^ numberFieldRank K := by
      rw [div_pow]
    _ ≤ (1 / 2 + 1 / (2 * (N : ℝ))) ^ numberFieldRank K := by
      gcongr

end

end FormalDerivativeElementary
