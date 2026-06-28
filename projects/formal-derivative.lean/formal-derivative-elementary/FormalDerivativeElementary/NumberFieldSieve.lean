import FormalDerivativeElementary.SquarefreePairDensity
import Mathlib.NumberTheory.NumberField.Basic

/-!
# 数域整数环的坐标方盒与固定理想计数

固定 `𝓞_K` 的整基，把计数区域定义为各坐标位于 `[0,N)` 的元素。
本文件建立区域基数、理想 `(2)` 的精确偶数坐标计数，以及有理主理想 `(m)`
的粗格点上界和有限并集估计；不证明一般素理想的完整周期主项、素位范数
尾和或数域自然密度。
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

/-- `[0,N)` 中 `m` 的整数倍数。 -/
def numberFieldMultiples (m N : ℕ) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) N).filter (fun c => (m : ℤ) ∣ c)

/-- 每个非负倍数对应唯一的非负商，且商不超过 `N/m`。 -/
theorem card_numberFieldMultiples_le (m N : ℕ) (hm : 0 < m) :
    (numberFieldMultiples m N).card ≤ N / m + 1 := by
  have hsubset : numberFieldMultiples m N ⊆
      (Finset.range (N / m + 1)).image (fun k : ℕ => (m * k : ℤ)) := by
    intro c hc
    rw [numberFieldMultiples, Finset.mem_filter] at hc
    obtain ⟨hcbox, ⟨k, hk⟩⟩ := hc
    have hc0 : 0 ≤ c := (Finset.mem_Ico.mp hcbox).1
    have hcN : c < N := (Finset.mem_Ico.mp hcbox).2
    have hk0 : 0 ≤ k := by
      rw [hk] at hc0
      exact nonneg_of_mul_nonneg_right hc0 (by exact_mod_cast hm)
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, (k₀ : ℤ) = k :=
      ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
    have hkm : k₀ * m ≤ N := by
      have hc' : (m * (k₀ : ℤ) : ℤ) < N := by simpa [hk, hk₀] using hcN
      have hle : m * k₀ ≤ N := by exact_mod_cast (le_of_lt hc')
      simpa [Nat.mul_comm] using hle
    have hkdiv : k₀ ≤ N / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hkm)
    rw [Finset.mem_image]
    refine ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hkdiv), ?_⟩
    rw [hk₀]
    exact hk.symm
  calc
    (numberFieldMultiples m N).card ≤
        ((Finset.range (N / m + 1)).image (fun k : ℕ => (m * k : ℤ))).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.range (N / m + 1)).card := Finset.card_image_le
    _ = N / m + 1 := Finset.card_range _

/-- 若 `x ∈ (m)`，则其每个整基坐标都被 `m` 整除。 -/
theorem numberFieldNatIdeal_coordinate_dvd {m : ℕ} {x : 𝓞 K}
    (hx : x ∈ Ideal.span {((m : ℕ) : 𝓞 K)})
    (i : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    (m : ℤ) ∣ (numberFieldBasis K).equivFun x i := by
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hx
  rw [hy, show (m : 𝓞 K) * y = (m : ℤ) • y by simp, map_smul]
  exact ⟨(numberFieldBasis K).equivFun y i, by simp⟩

/-- 坐标方盒中属于主理想 `(m)` 的元素。 -/
def numberFieldNatIdealBox (m N : ℕ) : Finset (𝓞 K) :=
  (numberFieldCoordinateBox K N).filter
    (fun x => x ∈ Ideal.span {((m : ℕ) : 𝓞 K)})

/-- 主理想 `(m)` 的方盒点注入各坐标的 `m`-倍数集合。 -/
theorem card_numberFieldNatIdealBox_le_multiples (m N : ℕ) :
    (numberFieldNatIdealBox K m N).card ≤
      ∏ _i : Free.ChooseBasisIndex ℤ (𝓞 K), (numberFieldMultiples m N).card := by
  let e := (numberFieldBasis K).equivFun
  have himage : (numberFieldNatIdealBox K m N).card =
      ((numberFieldNatIdealBox K m N).image e).card := by
    rw [Finset.card_image_of_injective _ e.injective]
  rw [himage]
  have hsubset : (numberFieldNatIdealBox K m N).image e ⊆
      Fintype.piFinset (fun _ => numberFieldMultiples m N) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hxbox := (Finset.mem_filter.mp hx).1
    have hxideal := (Finset.mem_filter.mp hx).2
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxbox
    have hvcoord : v ∈ Fintype.piFinset (fun _ => Finset.Ico (0 : ℤ) N) := by
      simpa only [numberFieldCoordinateVectors] using hv
    have hev : e (numberFieldOfCoordinates K v) = v :=
      (numberFieldBasis K).equivFun.apply_symm_apply v
    rw [hev, Fintype.mem_piFinset]
    rw [Fintype.mem_piFinset] at hvcoord
    intro i
    have hdvd := numberFieldNatIdeal_coordinate_dvd K hxideal i
    rw [hev] at hdvd
    exact Finset.mem_filter.mpr ⟨hvcoord i, hdvd⟩
  calc
    ((numberFieldNatIdealBox K m N).image e).card ≤
        (Fintype.piFinset (fun _ => numberFieldMultiples m N)).card :=
      Finset.card_le_card hsubset
    _ = ∏ _i : Free.ChooseBasisIndex ℤ (𝓞 K), (numberFieldMultiples m N).card :=
      Fintype.card_piFinset _

/-- 主理想 `(m)` 的粗格点上界 `(N/m+1)^r`。 -/
theorem card_numberFieldNatIdealBox_le (m N : ℕ) (hm : 0 < m) :
    (numberFieldNatIdealBox K m N).card ≤ (N / m + 1) ^ numberFieldRank K := by
  calc
    (numberFieldNatIdealBox K m N).card ≤
        ∏ _i : Free.ChooseBasisIndex ℤ (𝓞 K), (numberFieldMultiples m N).card :=
      card_numberFieldNatIdealBox_le_multiples K m N
    _ ≤ ∏ _i : Free.ChooseBasisIndex ℤ (𝓞 K), (N / m + 1) := by
      apply Finset.prod_le_prod
      intro i hi
      exact card_numberFieldMultiples_le m N hm
    _ = (N / m + 1) ^ numberFieldRank K := by
      rw [Finset.prod_const, numberFieldRank]
      rfl

/-- 有限有理素位集合上的 `p²∣x` 坏点并集。 -/
def numberFieldPrimeSquareBadUnion (S : Finset ℕ) (N : ℕ) : Finset (𝓞 K) :=
  S.biUnion (fun p => numberFieldNatIdealBox K (p ^ 2) N)

/-- **通用并集接口在数域站的实际调用。** -/
theorem card_numberFieldPrimeSquareBadUnion_le (S : Finset ℕ) (N : ℕ)
    (hS : ∀ p ∈ S, 0 < p) :
    (numberFieldPrimeSquareBadUnion K S N).card ≤
      ∑ p ∈ S, (N / p ^ 2 + 1) ^ numberFieldRank K := by
  rw [numberFieldPrimeSquareBadUnion]
  calc
    (S.biUnion (fun p => numberFieldNatIdealBox K (p ^ 2) N)).card ≤
        ∑ p ∈ S, (numberFieldNatIdealBox K (p ^ 2) N).card :=
      card_finset_biUnion_le_sum _ _
    _ ≤ ∑ p ∈ S, (N / p ^ 2 + 1) ^ numberFieldRank K := by
      apply Finset.sum_le_sum
      intro p hp
      exact card_numberFieldNatIdealBox_le K (p ^ 2) N
        (pow_pos (hS p hp) 2)

/-- 固定 `m` 时的归一化主理想格点界；暂不令 `m` 随 `N` 增长。 -/
theorem numberFieldNatIdealBox_ratio_le (m N : ℕ) (hm : 0 < m) (hN : 0 < N) :
    ((numberFieldNatIdealBox K m N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
      (1 / (m : ℝ) + 1 / (N : ℝ)) ^ numberFieldRank K := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hcard : ((numberFieldNatIdealBox K m N).card : ℝ) ≤
      ((N / m + 1 : ℕ) : ℝ) ^ numberFieldRank K := by
    exact_mod_cast card_numberFieldNatIdealBox_le K m N hm
  have hbase : (((N / m + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
      1 / (m : ℝ) + 1 / (N : ℝ) := by
    have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := Nat.cast_div_le
    rw [Nat.cast_add, Nat.cast_one]
    calc
      (((N / m : ℕ) : ℝ) + 1) / (N : ℝ) ≤ ((N : ℝ) / (m : ℝ) + 1) / (N : ℝ) := by
        gcongr
      _ = 1 / (m : ℝ) + 1 / (N : ℝ) := by
        field_simp
  calc
    ((numberFieldNatIdealBox K m N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
        ((N / m + 1 : ℕ) : ℝ) ^ numberFieldRank K / (N : ℝ) ^ numberFieldRank K := by
      gcongr
    _ = ((((N / m + 1 : ℕ) : ℝ) / (N : ℝ))) ^ numberFieldRank K := by
      rw [div_pow]
    _ ≤ (1 / (m : ℝ) + 1 / (N : ℝ)) ^ numberFieldRank K := by
      gcongr

/-- 主理想 `(m)` 的范数为 `m^r`，把格点界与范数参数连接起来。 -/
theorem numberField_absNorm_natCast (m : ℕ) :
    Ideal.absNorm (Ideal.span {((m : ℕ) : 𝓞 K)}) = m ^ numberFieldRank K := by
  rw [Ideal.absNorm_span_natCast, numberFieldRank]
  exact congrArg (fun n => m ^ n) (Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 K))

section GeneralIdeal

/-- 整数乘以固定整基元素，送到 `𝓞_K ⧸ I` 的加法同态。 -/
noncomputable def numberFieldBasisMultipleMap (I : Ideal (𝓞 K))
    (i : Free.ChooseBasisIndex ℤ (𝓞 K)) : ℤ →+ (𝓞 K ⧸ I) :=
  (Ideal.Quotient.mk I).toAddMonoidHom.comp
    ((AddMonoidHom.mulRight (numberFieldBasis K i)).comp (Int.castAddHom (𝓞 K)))

/-- 从坐标剩余向量到 `𝓞_K ⧸ I` 的加法同态。 -/
noncomputable def numberFieldCoordinateQuotientMap (I : Ideal (𝓞 K)) (Q : ℕ)
    (hQ : (Q : 𝓞 K) ∈ I) :
    (Free.ChooseBasisIndex ℤ (𝓞 K) → ZMod Q) →+ (𝓞 K ⧸ I) :=
  ∑ i, (ZMod.lift Q ⟨numberFieldBasisMultipleMap K I i, by
    rw [numberFieldBasisMultipleMap, AddMonoidHom.comp_apply,
      AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply]
    have hQ' : (Int.castAddHom (𝓞 K) (Q : ℤ)) ∈ I := by simpa using hQ
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (I.mul_mem_right _ hQ')⟩).comp
      (Pi.evalAddMonoidHom (fun _ => ZMod Q) i)

/-- 坐标剩余映射把整系数坐标向量送到对应的整基元素。 -/
theorem numberFieldCoordinateQuotientMap_apply_int (I : Ideal (𝓞 K)) (Q : ℕ)
    (hQ : (Q : 𝓞 K) ∈ I) (v : Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ) :
    numberFieldCoordinateQuotientMap K I Q hQ (fun i => (v i : ZMod Q)) =
      Ideal.Quotient.mk I (numberFieldOfCoordinates K v) := by
  rw [numberFieldCoordinateQuotientMap,
    AddMonoidHom.finsetSum_apply _ Finset.univ,
    numberFieldOfCoordinates, Basis.equivFun_symm_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply, ZMod.lift_coe]
  change numberFieldBasisMultipleMap K I i (v i) = Ideal.Quotient.mk I (v i • numberFieldBasis K i)
  rw [numberFieldBasisMultipleMap, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.mulRight_apply]
  exact congrArg (Ideal.Quotient.mk I) (zsmul_eq_mul (numberFieldBasis K i) (v i)).symm

/-- `Q ∈ I` 保证坐标剩余映射定义良好；这里记录 `Q` 本身映到零。 -/
theorem numberFieldCoordinateQuotientMap_natCast (I : Ideal (𝓞 K)) (Q : ℕ)
    (hQ : (Q : 𝓞 K) ∈ I) :
    numberFieldCoordinateQuotientMap K I Q hQ (fun _ => (Q : ZMod Q)) = 0 := by
  rw [numberFieldCoordinateQuotientMap,
    AddMonoidHom.finsetSum_apply _ Finset.univ]
  apply Finset.sum_eq_zero
  intro i hi
  simp only [AddMonoidHom.comp_apply, Pi.evalAddMonoidHom_apply]
  change (ZMod.lift Q ⟨numberFieldBasisMultipleMap K I i, _⟩) (Q : ZMod Q) = 0
  rw [show (Q : ZMod Q) = ((Q : ℤ) : ZMod Q) by norm_cast, ZMod.lift_coe]
  have hQ' : (Int.castAddHom (𝓞 K) (Q : ℤ)) ∈ I := by simpa using hQ
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (I.mul_mem_right _ hQ')

/-- 坐标剩余映射满射，因为每个整数环元素都有整基坐标。 -/
theorem numberFieldCoordinateQuotientMap_surjective (I : Ideal (𝓞 K)) (Q : ℕ)
    (hQ : (Q : 𝓞 K) ∈ I) :
    Function.Surjective (numberFieldCoordinateQuotientMap K I Q hQ) := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  let v := (numberFieldBasis K).equivFun x
  refine ⟨fun i => (v i : ZMod Q), ?_⟩
  rw [numberFieldCoordinateQuotientMap_apply_int]
  congr 1
  exact (numberFieldBasis K).equivFun.symm_apply_apply x

/-- 模 `Q` 坐标向量的总数为 `Q^r`。 -/
theorem card_zmodCoordinateVectors (Q : ℕ) [NeZero Q] :
    Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 K) → ZMod Q) = Q ^ numberFieldRank K := by
  rw [Fintype.card_fun, ZMod.card, numberFieldRank]

/-- 满射坐标映射的核大小为 `Q^r / absNorm I`。 -/
theorem card_numberFieldCoordinateQuotientMap_ker (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (Q : ℕ) (hQ : Q = Ideal.absNorm I) (hQmem : (Q : 𝓞 K) ∈ I) :
    Nat.card (numberFieldCoordinateQuotientMap K I Q hQmem).ker =
      Q ^ numberFieldRank K / Ideal.absNorm I := by
  have hnorm : Ideal.absNorm I = Submodule.cardQuot I := Ideal.absNorm_of_ne_bot hI
  have hQpos : 0 < Q := by
    rw [hQ, hnorm]
    exact Ring.HasFiniteQuotients.cardQuot_pos I hI
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have hfinite : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI
  letI : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  have hsurj := numberFieldCoordinateQuotientMap_surjective K I Q hQmem
  have hcard := AddSubgroup.card_ker_mul_card_of_surjective hsurj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, card_zmodCoordinateVectors] at hcard
  have hquot : Fintype.card (𝓞 K ⧸ I) = Ideal.absNorm I := by
    rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, hnorm]
  rw [hquot, ← hQ] at hcard
  rw [Nat.mul_comm] at hcard
  have hker : Fintype.card (numberFieldCoordinateQuotientMap K I Q hQmem).ker =
      Q ^ numberFieldRank K / Q := Nat.eq_div_of_mul_eq_right hQpos.ne' hcard
  rw [Nat.card_eq_fintype_card, hker, hQ]

/-- `[0,N)` 中与固定 `r : ZMod Q` 同余的整数。 -/
def numberFieldFixedResidueCoordinates (Q N : ℕ) (r : ZMod Q) : Finset ℤ :=
  (Finset.Ico (0 : ℤ) N).filter (fun a => (a : ZMod Q) = r)

/-- 固定模 `Q` 剩余的坐标至多落在 `N/Q+1` 个等差项中。 -/
theorem card_numberFieldFixedResidueCoordinates_le (Q N : ℕ) [NeZero Q] (r : ZMod Q) :
    (numberFieldFixedResidueCoordinates Q N r).card ≤ N / Q + 1 := by
  have hsubset : numberFieldFixedResidueCoordinates Q N r ⊆
      (Finset.range (N / Q + 1)).image (fun k : ℕ => (r.val + Q * k : ℤ)) := by
    intro a ha
    rw [numberFieldFixedResidueCoordinates, Finset.mem_filter] at ha
    obtain ⟨hbox, hres⟩ := ha
    have ha0 : 0 ≤ a := (Finset.mem_Ico.mp hbox).1
    have haN : a < N := (Finset.mem_Ico.mp hbox).2
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = a :=
      ⟨a.toNat, Int.toNat_of_nonneg ha0⟩
    have hnN : n < N := by exact_mod_cast haN
    have hmod : n % Q = r.val := by
      rw [← ZMod.val_natCast Q n]
      congr 1
      exact_mod_cast hres
    have hdiv : n / Q ≤ N / Q := Nat.div_le_div_right (Nat.le_of_lt hnN)
    rw [Finset.mem_image]
    refine ⟨n / Q, Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv), ?_⟩
    have hdec := Nat.mod_add_div n Q
    rw [hmod] at hdec
    exact_mod_cast hdec
  calc
    (numberFieldFixedResidueCoordinates Q N r).card ≤
        ((Finset.range (N / Q + 1)).image (fun k : ℕ => (r.val + Q * k : ℤ))).card :=
      Finset.card_le_card hsubset
    _ ≤ (Finset.range (N / Q + 1)).card := Finset.card_image_le
    _ = N / Q + 1 := Finset.card_range _

/-- 同一模 `Q` 剩余向量的方盒坐标至多有 `(N/Q+1)^r` 种。 -/
theorem card_numberFieldCoordinateFiber_le (Q N : ℕ) [NeZero Q]
    (c : Free.ChooseBasisIndex ℤ (𝓞 K) → ZMod Q)
    (s : Finset (Free.ChooseBasisIndex ℤ (𝓞 K) → ℤ))
    (hs : s ⊆ numberFieldCoordinateVectors K N) :
    (s.filter (fun v => (fun i => (v i : ZMod Q)) = c)).card ≤
      (N / Q + 1) ^ numberFieldRank K := by
  have hsubset : s.filter (fun v => (fun i => (v i : ZMod Q)) = c) ⊆
      Fintype.piFinset (fun i => numberFieldFixedResidueCoordinates Q N (c i)) := by
    intro v hv
    have hvs : v ∈ s := (Finset.mem_filter.mp hv).1
    have hres : (fun i => (v i : ZMod Q)) = c := (Finset.mem_filter.mp hv).2
    have hvbox := hs hvs
    rw [numberFieldCoordinateVectors, Fintype.mem_piFinset] at hvbox
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_filter.mpr ⟨hvbox i, congrFun hres i⟩
  calc
    (s.filter (fun v => (fun i => (v i : ZMod Q)) = c)).card ≤
        (Fintype.piFinset (fun i => numberFieldFixedResidueCoordinates Q N (c i))).card :=
      Finset.card_le_card hsubset
    _ = ∏ i, (numberFieldFixedResidueCoordinates Q N (c i)).card :=
      Fintype.card_piFinset _
    _ ≤ ∏ _i : Free.ChooseBasisIndex ℤ (𝓞 K), (N / Q + 1) := by
      apply Finset.prod_le_prod
      intro i hi
      exact card_numberFieldFixedResidueCoordinates_le Q N (c i)
    _ = (N / Q + 1) ^ numberFieldRank K := by
      rw [Finset.prod_const, numberFieldRank]
      rfl

/-- 坐标方盒中属于任意理想 `I` 的元素。 -/
def numberFieldIdealBox (I : Ideal (𝓞 K)) (N : ℕ) : Finset (𝓞 K) :=
  (numberFieldCoordinateBox K N).filter (fun x => x ∈ I)

/-- 坐标映射下、落入商映射核的剩余向量有限集。 -/
def numberFieldCoordinateKernelFinset (I : Ideal (𝓞 K)) (Q : ℕ)
    (hQmem : (Q : 𝓞 K) ∈ I) [NeZero Q] :
    Finset (Free.ChooseBasisIndex ℤ (𝓞 K) → ZMod Q) :=
  Finset.univ.filter (fun c => numberFieldCoordinateQuotientMap K I Q hQmem c = 0)

/-- 核剩余类集合的基数等于坐标商同态的核基数。 -/
theorem card_numberFieldCoordinateKernelFinset (I : Ideal (𝓞 K)) (Q : ℕ)
    (hQmem : (Q : 𝓞 K) ∈ I) [NeZero Q] :
    (numberFieldCoordinateKernelFinset K I Q hQmem).card =
      Nat.card (numberFieldCoordinateQuotientMap K I Q hQmem).ker := by
  rw [Nat.card_eq_fintype_card]
  change (Finset.univ.filter (fun c =>
    numberFieldCoordinateQuotientMap K I Q hQmem c = 0)).card = _
  simp only [← AddMonoidHom.mem_ker]
  exact (Fintype.card_subtype (fun c =>
    c ∈ (numberFieldCoordinateQuotientMap K I Q hQmem).ker)).symm

/-- **任意非零理想的显式坐标方盒格点上界。**

取 `Q=absNorm I`。每个模 `Q` 核剩余类对应至多 `(N/Q+1)^r` 个坐标向量，
核大小为 `Q^r/Q`。 -/
theorem card_numberFieldIdealBox_le (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) (N : ℕ) :
    (numberFieldIdealBox K I N).card ≤
      (N / Ideal.absNorm I + 1) ^ numberFieldRank K *
        (Ideal.absNorm I ^ numberFieldRank K / Ideal.absNorm I) := by
  let Q := Ideal.absNorm I
  have hnorm : Ideal.absNorm I = Submodule.cardQuot I := Ideal.absNorm_of_ne_bot hI
  have hQpos : 0 < Q := by
    dsimp [Q]
    rw [hnorm]
    exact Ring.HasFiniteQuotients.cardQuot_pos I hI
  haveI : NeZero Q := ⟨hQpos.ne'⟩
  have hQmem : (Q : 𝓞 K) ∈ I := Ideal.absNorm_mem I
  let e := (numberFieldBasis K).equivFun
  let s := (numberFieldIdealBox K I N).image e
  have hscoord : s ⊆ numberFieldCoordinateVectors K N := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have xbox := (Finset.mem_filter.mp hx).1
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp xbox
    have hev : e (numberFieldOfCoordinates K u) = u :=
      (numberFieldBasis K).equivFun.apply_symm_apply u
    rw [hev]
    exact hu
  have hsmap : ∀ v ∈ s, (fun i => (v i : ZMod Q)) ∈
      numberFieldCoordinateKernelFinset K I Q hQmem := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hxI := (Finset.mem_filter.mp hx).2
    rw [numberFieldCoordinateKernelFinset, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [numberFieldCoordinateQuotientMap_apply_int K I Q hQmem (e x)]
    have hof : numberFieldOfCoordinates K (e x) = x :=
      (numberFieldBasis K).equivFun.symm_apply_apply x
    rw [hof]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hxI
  have hfiber : ∀ c ∈ numberFieldCoordinateKernelFinset K I Q hQmem,
      (s.filter (fun v => (fun i => (v i : ZMod Q)) = c)).card ≤
        (N / Q + 1) ^ numberFieldRank K := by
    intro c hc
    exact card_numberFieldCoordinateFiber_le K Q N c s hscoord
  have hcover := Finset.card_le_mul_card_image_of_maps_to hsmap
    ((N / Q + 1) ^ numberFieldRank K) hfiber
  have hscard : s.card = (numberFieldIdealBox K I N).card :=
    Finset.card_image_of_injective _ e.injective
  rw [← hscard]
  calc
    s.card ≤ (N / Q + 1) ^ numberFieldRank K *
        (numberFieldCoordinateKernelFinset K I Q hQmem).card := hcover
    _ = (N / Q + 1) ^ numberFieldRank K *
        (Q ^ numberFieldRank K / Ideal.absNorm I) := by
      rw [card_numberFieldCoordinateKernelFinset,
        card_numberFieldCoordinateQuotientMap_ker K I hI Q rfl hQmem]
    _ = (N / Ideal.absNorm I + 1) ^ numberFieldRank K *
        (Ideal.absNorm I ^ numberFieldRank K / Ideal.absNorm I) := by rfl

/-- 数域秩为正。 -/
theorem numberFieldRank_pos : 0 < numberFieldRank K := by
  rw [numberFieldRank, ← Module.finrank_eq_card_chooseBasisIndex ℤ (𝓞 K)]
  exact Module.finrank_pos

/-- 非零理想的核大小可写成 `Q^(r-1)`。 -/
theorem numberField_absNorm_pow_div (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Ideal.absNorm I ^ numberFieldRank K / Ideal.absNorm I =
      Ideal.absNorm I ^ (numberFieldRank K - 1) := by
  have hQpos : 0 < Ideal.absNorm I := by
    rw [Ideal.absNorm_of_ne_bot hI]
    exact Ring.HasFiniteQuotients.cardQuot_pos I hI
  exact (Nat.pow_sub_one hQpos.ne' (numberFieldRank_pos K).ne').symm

/-- 固定非零理想的归一化坐标盒上界；不声称 `Q` 随 `N` 增长时仍有统一误差。 -/
theorem numberFieldIdealBox_ratio_le (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (N : ℕ) (hN : 0 < N) :
    ((numberFieldIdealBox K I N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
      (1 / (Ideal.absNorm I : ℝ) + 1 / (N : ℝ)) ^ numberFieldRank K *
        (Ideal.absNorm I : ℝ) ^ (numberFieldRank K - 1) := by
  have hQpos : 0 < Ideal.absNorm I := by
    rw [Ideal.absNorm_of_ne_bot hI]
    exact Ring.HasFiniteQuotients.cardQuot_pos I hI
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hQreal : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hQpos
  have hcard := card_numberFieldIdealBox_le K I hI N
  rw [numberField_absNorm_pow_div K I hI] at hcard
  have hcard' : ((numberFieldIdealBox K I N).card : ℝ) ≤
      ((N / Ideal.absNorm I + 1 : ℕ) : ℝ) ^ numberFieldRank K *
        (Ideal.absNorm I : ℝ) ^ (numberFieldRank K - 1) := by
    exact_mod_cast hcard
  have hbase : (((N / Ideal.absNorm I + 1 : ℕ) : ℝ) / (N : ℝ)) ≤
      1 / (Ideal.absNorm I : ℝ) + 1 / (N : ℝ) := by
    have hdiv : ((N / Ideal.absNorm I : ℕ) : ℝ) ≤
        (N : ℝ) / (Ideal.absNorm I : ℝ) := Nat.cast_div_le
    rw [Nat.cast_add, Nat.cast_one]
    calc
      (((N / Ideal.absNorm I : ℕ) : ℝ) + 1) / (N : ℝ) ≤
          ((N : ℝ) / (Ideal.absNorm I : ℝ) + 1) / (N : ℝ) := by gcongr
      _ = 1 / (Ideal.absNorm I : ℝ) + 1 / (N : ℝ) := by field_simp
  calc
    ((numberFieldIdealBox K I N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
        (((N / Ideal.absNorm I + 1 : ℕ) : ℝ) ^ numberFieldRank K *
          (Ideal.absNorm I : ℝ) ^ (numberFieldRank K - 1)) /
            (N : ℝ) ^ numberFieldRank K := by gcongr
    _ = ((((N / Ideal.absNorm I + 1 : ℕ) : ℝ) / (N : ℝ)) ^ numberFieldRank K) *
          (Ideal.absNorm I : ℝ) ^ (numberFieldRank K - 1) := by
      rw [div_pow]
      ring
    _ ≤ (1 / (Ideal.absNorm I : ℝ) + 1 / (N : ℝ)) ^ numberFieldRank K *
          (Ideal.absNorm I : ℝ) ^ (numberFieldRank K - 1) := by
      gcongr

/-- 有限个理想平方 `P_i²` 的坐标盒坏点并集。 -/
def numberFieldIdealSquareBadUnion {ι : Type*} (s : Finset ι)
    (P : ι → Ideal (𝓞 K)) (N : ℕ) : Finset (𝓞 K) :=
  s.biUnion (fun i => numberFieldIdealBox K (P i ^ 2) N)

/-- **按理想范数表达的有限平方坏点并集界。**

`absNorm (P i²) = absNorm(P i)²`，因此这是后续素位范数尾和的直接有限输入；
本定理不处理无限素位计数或级数收敛。 -/
theorem card_numberFieldIdealSquareBadUnion_le {ι : Type*} (s : Finset ι)
    (P : ι → Ideal (𝓞 K)) (N : ℕ) (hP : ∀ i ∈ s, P i ≠ ⊥) :
    (numberFieldIdealSquareBadUnion K s P N).card ≤
      ∑ i ∈ s, (N / (Ideal.absNorm (P i) ^ 2) + 1) ^ numberFieldRank K *
        ((Ideal.absNorm (P i) ^ 2) ^ numberFieldRank K /
          (Ideal.absNorm (P i) ^ 2)) := by
  rw [numberFieldIdealSquareBadUnion]
  calc
    (s.biUnion (fun i => numberFieldIdealBox K (P i ^ 2) N)).card ≤
        ∑ i ∈ s, (numberFieldIdealBox K (P i ^ 2) N).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ i ∈ s, (N / Ideal.absNorm (P i ^ 2) + 1) ^ numberFieldRank K *
        (Ideal.absNorm (P i ^ 2) ^ numberFieldRank K /
          Ideal.absNorm (P i ^ 2)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact card_numberFieldIdealBox_le K (P i ^ 2)
        (pow_ne_zero 2 (hP i hi)) N
    _ ≤ ∑ i ∈ s, (N / (Ideal.absNorm (P i) ^ 2) + 1) ^ numberFieldRank K *
        ((Ideal.absNorm (P i) ^ 2) ^ numberFieldRank K /
          (Ideal.absNorm (P i) ^ 2)) := by
      apply le_of_eq
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_pow Ideal.absNorm (P i) 2]

/-- 在活跃范围 `Q≤N` 内，固定理想的归一化计数有统一的 `2^r/Q` 上界。 -/
theorem numberFieldIdealBox_ratio_le_two_pow_div (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (N : ℕ) (hN : 0 < N) (hQN : Ideal.absNorm I ≤ N) :
    ((numberFieldIdealBox K I N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
      (2 : ℝ) ^ numberFieldRank K / (Ideal.absNorm I : ℝ) := by
  have hQpos : 0 < Ideal.absNorm I := by
    rw [Ideal.absNorm_of_ne_bot hI]
    exact Ring.HasFiniteQuotients.cardQuot_pos I hI
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hQreal : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hQpos
  have hQNreal : (Ideal.absNorm I : ℝ) ≤ N := by exact_mod_cast hQN
  have hinv : 1 / (N : ℝ) ≤ 1 / (Ideal.absNorm I : ℝ) :=
    one_div_le_one_div_of_le hQreal hQNreal
  have hbase : 1 / (Ideal.absNorm I : ℝ) + 1 / (N : ℝ) ≤
      2 / (Ideal.absNorm I : ℝ) := by
    rw [show (2 : ℝ) / (Ideal.absNorm I : ℝ) =
      1 / (Ideal.absNorm I : ℝ) + 1 / (Ideal.absNorm I : ℝ) by ring]
    exact add_le_add le_rfl hinv
  calc
    ((numberFieldIdealBox K I N).card : ℝ) / (N : ℝ) ^ numberFieldRank K ≤
        (1 / (Ideal.absNorm I : ℝ) + 1 / (N : ℝ)) ^ numberFieldRank K *
          (Ideal.absNorm I : ℝ) ^ (numberFieldRank K - 1) :=
      numberFieldIdealBox_ratio_le K I hI N hN
    _ ≤ (2 / (Ideal.absNorm I : ℝ)) ^ numberFieldRank K *
          (Ideal.absNorm I : ℝ) ^ (numberFieldRank K - 1) := by
      gcongr
    _ = (2 : ℝ) ^ numberFieldRank K / (Ideal.absNorm I : ℝ) := by
      rw [div_pow]
      have hr : numberFieldRank K = (numberFieldRank K - 1) + 1 :=
        (Nat.sub_add_cancel (numberFieldRank_pos K)).symm
      nth_rewrite 2 [hr]
      rw [pow_succ]
      field_simp

/-- **活跃素位平方的归一化有限并集界。**

只对 `absNorm(P i)² ≤ N` 的项求和；更大的平方在相应坐标盒中未必为空，
但此定理不处理它们，也不声称无限素位级数已经收敛。 -/
theorem card_numberFieldIdealSquareBadUnion_ratio_le {ι : Type*} (s : Finset ι)
    (P : ι → Ideal (𝓞 K)) (N : ℕ) (hN : 0 < N)
    (hP : ∀ i ∈ s, P i ≠ ⊥)
    (hactive : ∀ i ∈ s, Ideal.absNorm (P i) ^ 2 ≤ N) :
    ((numberFieldIdealSquareBadUnion K s P N).card : ℝ) /
        (N : ℝ) ^ numberFieldRank K ≤
      ∑ i ∈ s, (2 : ℝ) ^ numberFieldRank K / (Ideal.absNorm (P i) ^ 2 : ℝ) := by
  have hunion : (numberFieldIdealSquareBadUnion K s P N).card ≤
      ∑ i ∈ s, (numberFieldIdealBox K (P i ^ 2) N).card := by
    rw [numberFieldIdealSquareBadUnion]
    exact Finset.card_biUnion_le
  have hcast : ((numberFieldIdealSquareBadUnion K s P N).card : ℝ) ≤
      ∑ i ∈ s, ((numberFieldIdealBox K (P i ^ 2) N).card : ℝ) := by
    exact_mod_cast hunion
  calc
    ((numberFieldIdealSquareBadUnion K s P N).card : ℝ) /
        (N : ℝ) ^ numberFieldRank K ≤
        (∑ i ∈ s, ((numberFieldIdealBox K (P i ^ 2) N).card : ℝ)) /
          (N : ℝ) ^ numberFieldRank K := by gcongr
    _ = ∑ i ∈ s, ((numberFieldIdealBox K (P i ^ 2) N).card : ℝ) /
          (N : ℝ) ^ numberFieldRank K := by
      simp only [div_eq_mul_inv]
      rw [Finset.sum_mul]
    _ ≤ ∑ i ∈ s, (2 : ℝ) ^ numberFieldRank K /
          (Ideal.absNorm (P i ^ 2) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hI : P i ^ 2 ≠ ⊥ := pow_ne_zero 2 (hP i hi)
      have hQ : Ideal.absNorm (P i ^ 2) ≤ N := by
        rw [map_pow Ideal.absNorm (P i) 2]
        exact hactive i hi
      exact numberFieldIdealBox_ratio_le_two_pow_div K (P i ^ 2) hI N hN hQ
    _ = ∑ i ∈ s, (2 : ℝ) ^ numberFieldRank K /
          (Ideal.absNorm (P i) ^ 2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_pow Ideal.absNorm (P i) 2]
      norm_cast

end GeneralIdeal

end

end FormalDerivativeElementary
