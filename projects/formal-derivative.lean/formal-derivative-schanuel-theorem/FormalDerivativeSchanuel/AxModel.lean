import FormalDerivativeSchanuel.AxNormGeneral
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# 坐标域与模型构造（第一段）

从原题数据 `E = C(xᵢ, yᵢ)` 与任意非零整数向量 `a` 出发，构造检测行所需的模型：

1. 坐标域 `E = C(xᵢ, yᵢ)`，作为 `↥C` 上的中间域；
2. 乘积 `w = ∏ yᵢ ^ aᵢ` 落在 `E` 中；
3. `w` 在 `↥C` 上超越（乘法独立性），故可视作 `↥E / ↥C` 的超越元；
4. 把 `{w}` 扩为 `↥E / ↥C` 的超越基 `B`。

后续段落将取 `k = C(B ∖ {w})`、`F = k(w)`，用 `RatFunc.algEquivOfTranscendental`
得到 `k(T) ≃ F` 与 `E/F` 有限，并保留 `rᵢ = ord₀ ∘ N_{E/F}`。
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxModel

open Polynomial
open FormalDerivative

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

local notation "Ck" => constantSubfield D hD

variable {ι : Type*} [Fintype ι]

/-- 坐标生成域 `E = C(xᵢ, yᵢ)`。 -/
noncomputable abbrev coordField (x : ι → K) (y : ι → Kˣ) : IntermediateField ↥Ck K :=
  IntermediateField.adjoin ↥Ck ((Set.range x) ∪ (Set.range fun i => (y i : K)))

/-- 每个 `xᵢ` 属于坐标域。 -/
theorem mem_coordField_x (x : ι → K) (y : ι → Kˣ) (i : ι) :
    x i ∈ coordField D hD x y :=
  IntermediateField.subset_adjoin ↥Ck _ (Or.inl ⟨i, rfl⟩)

/-- 每个 `yᵢ` 属于坐标域。 -/
theorem mem_coordField_y (x : ι → K) (y : ι → Kˣ) (i : ι) :
    (y i : K) ∈ coordField D hD x y :=
  IntermediateField.subset_adjoin ↥Ck _ (Or.inr ⟨i, rfl⟩)

/-- 任意整数向量给出的乘积 `w = ∏ yᵢ ^ aᵢ` 属于坐标域（以 `K` 中元素陈述）。 -/
theorem prod_mem_coordField (x : ι → K) (y : ι → Kˣ) (a : ι → ℤ) :
    (∏ i, (y i : K) ^ a i) ∈ coordField D hD x y := by
  classical
  refine Subfield.prod_mem (coordField D hD x y).toSubfield (fun i _ => ?_)
  exact Subfield.zpow_mem (coordField D hD x y).toSubfield
    (mem_coordField_y D hD x y i) (a i)

/-- 单位乘积强制到 `K` 后等于各因子强制后取整数幂的乘积。 -/
theorem prod_val_eq (y : ι → Kˣ) (a : ι → ℤ) :
    ((∏ i, y i ^ a i : Kˣ) : K) = ∏ i, (y i : K) ^ a i := by
  classical
  simp [Units.val_zpow_eq_zpow_val]

/-- 坐标域中的乘积元 `w = ∏ yᵢ ^ aᵢ`。 -/
noncomputable abbrev prodW (x : ι → K) (y : ι → Kˣ) (a : ι → ℤ) :
    ↥(coordField D hD x y) :=
  ⟨∏ i, (y i : K) ^ a i, prod_mem_coordField D hD x y a⟩

/-- **乘法独立给出乘积超越**：若 `∏ yᵢ ^ bᵢ ∈ C` 只在 `b = 0` 时成立，则对每个
`a ≠ 0`，乘积 `w = ∏ yᵢ ^ aᵢ`（作为坐标域的元素）在 `↥C` 上超越。 -/
theorem transcendental_coordField (x : ι → K) (y : ι → Kˣ) {a : ι → ℤ} (ha : a ≠ 0)
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0) :
    Transcendental ↥Ck
      (⟨∏ i, (y i : K) ^ a i, prod_mem_coordField D hD x y a⟩ :
        ↥(coordField D hD x y)) := by
  intro halg
  have htrans : Transcendental ↥Ck (((∏ i, y i ^ a i : Kˣ) : K)) :=
    AxNormGeneral.transcendental_prod_zpow_of_independent D hD
      (fun b hb => hind b (by rwa [prod_val_eq] at hb)) ha
  rw [prod_val_eq] at htrans
  apply htrans
  obtain ⟨p, hp0, hp⟩ := halg
  refine ⟨p, hp0, ?_⟩
  have h0 : (IntermediateField.val (coordField D hD x y))
      (Polynomial.aeval ⟨∏ i, (y i : K) ^ a i,
        prod_mem_coordField D hD x y a⟩ p) = 0 := by
    rw [hp, map_zero]
  rwa [← Polynomial.aeval_algHom_apply] at h0

/-- 把 `{w}` 扩为坐标域 `↥E / ↥C` 的超越基，其中 `w = ∏ yᵢ ^ aᵢ`。 -/
theorem exists_transcendenceBasis_containing (x : ι → K) (y : ι → Kˣ) {a : ι → ℤ}
    (ha : a ≠ 0)
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0) :
    ∃ B : Set ↥(coordField D hD x y),
      (⟨∏ i, (y i : K) ^ a i, prod_mem_coordField D hD x y a⟩ :
        ↥(coordField D hD x y)) ∈ B ∧
      IsTranscendenceBasis ↥Ck ((↑) : B → ↥(coordField D hD x y)) := by
  classical
  let w : ↥(coordField D hD x y) :=
    ⟨∏ i, (y i : K) ^ a i, prod_mem_coordField D hD x y a⟩
  have hw : Transcendental ↥Ck w := transcendental_coordField D hD x y ha hind
  haveI : Subsingleton ({w} : Set ↥(coordField D hD x y)) := by
    constructor
    intro s t
    exact Subtype.ext (s.2.trans t.2.symm)
  have hAI : AlgebraicIndepOn ↥Ck id ({w} : Set ↥(coordField D hD x y)) := by
    rw [AlgebraicIndepOn, algebraicIndependent_singleton_iff ⟨w, rfl⟩]
    simpa using hw
  obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset (R := ↥Ck) hAI
  exact ⟨B, hsub (Set.mem_singleton w), hB⟩

/-! ## 模型：`k = C(B ∖ {w})`，`F = k(w) ≃ k(T)` -/

/-- 超越基去掉 `w` 后其余基元在 `C` 上生成的域 `k`。 -/
noncomputable abbrev baseField (x : ι → K) (y : ι → Kˣ)
    (B : Set ↥(coordField D hD x y)) (w : ↥(coordField D hD x y)) :
    IntermediateField ↥Ck ↥(coordField D hD x y) :=
  IntermediateField.adjoin ↥Ck (B \ {w})

/-- **`w` 在 `k` 上超越**：超越基中其余基元生成的域不包含 `w`。 -/
theorem transcendental_over_baseField (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(coordField D hD x y)}
    (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(coordField D hD x y)))
    {w : ↥(coordField D hD x y)} (hw : w ∈ B) :
    Transcendental ↥(baseField D hD x y B w) w := by
  have hx : AlgebraicIndependent ↥Ck ((↑) : B → ↥(coordField D hD x y)) := hB.1
  have himg : ((↑) : B → ↥(coordField D hD x y)) '' {i : B | (i : ↥(coordField D hD x y)) ≠ w}
      = B \ {w} := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.2, ha⟩
    · rintro ⟨hzB, hzw⟩
      exact ⟨⟨z, hzB⟩, by simpa using hzw, rfl⟩
  have h := hx.transcendental_adjoin (s := {i : B | (i : ↥(coordField D hD x y)) ≠ w})
    (i := ⟨w, hw⟩) (by simp)
  rw [himg] at h
  -- `h : Transcendental (Algebra.adjoin ↥Ck (B \ {w})) w`
  -- `k` 是上述子代数的分式域；代数扩张保持超越性
  haveI : IsScalarTower (Algebra.adjoin ↥Ck (B \ {w}))
      ↥(baseField D hD x y B w) ↥(coordField D hD x y) :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  exact h.extendScalars ↥(baseField D hD x y B w)

/-- 模型上层域 `F = k(w)`。 -/
noncomputable abbrev topField (x : ι → K) (y : ι → Kˣ)
    (B : Set ↥(coordField D hD x y)) (w : ↥(coordField D hD x y)) :
    IntermediateField ↥(baseField D hD x y B w) ↥(coordField D hD x y) :=
  IntermediateField.adjoin ↥(baseField D hD x y B w) ({w} : Set ↥(coordField D hD x y))

/-- **模型等价**：`k(T) ≃ₐ[k] k(w) = F`，`T ↦ w`。 -/
noncomputable abbrev modelEquiv (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(coordField D hD x y)}
    (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(coordField D hD x y)))
    {w : ↥(coordField D hD x y)} (hw : w ∈ B) :
    RatFunc ↥(baseField D hD x y B w) ≃ₐ[↥(baseField D hD x y B w)]
      ↥(topField D hD x y B w) :=
  RatFunc.algEquivOfTranscendental w (transcendental_over_baseField D hD x y hB hw)

/-- 模型等价把 `T` 送到生成元 `w`。 -/
theorem modelEquiv_X (x : ι → K) (y : ι → Kˣ)
    {B : Set ↥(coordField D hD x y)}
    (hB : IsTranscendenceBasis ↥Ck ((↑) : B → ↥(coordField D hD x y)))
    {w : ↥(coordField D hD x y)} (hw : w ∈ B) :
    modelEquiv D hD x y hB hw (RatFunc.X (K := ↥(baseField D hD x y B w))) =
      IntermediateField.AdjoinSimple.gen ↥(baseField D hD x y B w) w := by
  apply Subtype.ext
  rw [IntermediateField.AdjoinSimple.coe_gen]
  exact RatFunc.algEquivOfTranscendental_X w
    (transcendental_over_baseField D hD x y hB hw)

end AxModel

end FormalDerivativeSchanuel
