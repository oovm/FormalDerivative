import FormalDerivativeSchanuel.AxRowSpan
import FormalDerivativeSchanuel.AxRowRelation
import FormalDerivativeSchanuel.AxN2Rank
import FormalDerivativeSchanuel.DifferentialForms

/-!
# 最小支撑下降：把常系数无关提升为 `K`-线性无关

[AxRowSpan.constant_relation_free](./AxRowSpan.lean) 给出：配对形式之间**常系数**关系
必为零。本文件用原导子 `D` 的 Cartan 公式把任意 `K`-线性关系下降为常系数关系：

1. `sum_deriv_smul_eq_zero`：若 `∑ gᵢ • ωᵢ = 0`，则 `∑ (D gᵢ) • ωᵢ = 0`。
   对每个导子 `δ` 求值并求导，Cartan 公式把 `D` 作用在形式上的那一项换成交换子，
   而关系本身把它消掉，只剩 `∑ (D gᵢ) ⟨δ, ωᵢ⟩ = 0`；求值非退化给出结论。
2. `linearIndependent_of_cartan`：取支撑最小的非零关系，归一化一个系数为 `1`。
   上一条给出支撑严格更小的关系（归一化位置的导数为零），与最小性矛盾，
   除非所有系数都被 `D` 杀死，即全在常数域 `C`；再由常系数无关得矛盾。
3. 对配对形式 `ωᵢ = dlog yᵢ − dxᵢ` 实例化：常系数无关来自
   [AxRowRelation.exists_row_detecting_and_annihilating](./AxRowRelation.lean) 的同一行。
4. `finrank_kaehler_ge_card_add_one`：`n` 个独立形式落在求值核中，另有非零 `Dxᵢ`，
   故 `dim_K Ω(K⁄C) ≥ n + 1`。
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxLogIndependence

open FormalDerivative
open AxN2Forms

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

local notation "Ck" => constantSubfield D hD

variable {ι : Type*} [Fintype ι]

/-! ## Cartan 闭合与最小支撑下降 -/

/-- **关系求导仍消去**：这是一个形式层的 Cartan 计算，不依赖具体的配对形式。 -/
theorem sum_deriv_smul_eq_zero (ω : ι → KaehlerDifferential Ck K)
    (hcartan : ∀ (i : ι) (δ : Derivation Ck K K),
      D (evalAt D hD δ (ω i)) = evalAt D hD ⁅derivationOf D hD, δ⁆ (ω i))
    (g : ι → K) (hg : ∑ i, g i • ω i = 0) :
    ∑ i, D (g i) • ω i = 0 := by
  classical
  apply kaehler_eq_zero_of_eval_eq_zero D hD
  intro δ
  let e : ι → K := fun i => evalAt D hD δ (ω i)
  let e' : ι → K := fun i => evalAt D hD ⁅derivationOf D hD, δ⁆ (ω i)
  have hsum' : ∑ i, g i * e i = 0 := by
    have h := congrArg (evalAt D hD δ) hg
    rw [map_zero, map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hsum'' : ∑ i, g i * e' i = 0 := by
    have h := congrArg (evalAt D hD ⁅derivationOf D hD, δ⁆) hg
    rw [map_zero, map_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hderiv : D (∑ i, g i * e i) = ∑ i, (g i * e' i + e i * D (g i)) := by
    rw [show D (∑ i, g i * e i) =
      (derivationOf D hD).toLinearMap (∑ i, g i * e i) from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (derivationOf D hD) (g i * e i) = g i * e' i + e i * D (g i)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show (derivationOf D hD) (e i) = e' i from hcartan i δ]
    rw [show (derivationOf D hD) (g i) = D (g i) from rfl]
  have h0 : D (∑ i, g i * e i) = 0 := by rw [hsum', hD.map_zero]
  rw [hderiv, Finset.sum_add_distrib, hsum'', zero_add] at h0
  rw [map_sum]
  rw [show ∑ i, evalAt D hD δ (D (g i) • ω i) = ∑ i, e i * D (g i) from by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]]
  exact h0

/-- **最小支撑下降**：Cartan 闭合且常系数无关，则 `K`-线性无关。 -/
theorem linearIndependent_of_cartan (ω : ι → KaehlerDifferential Ck K)
    (hcartan : ∀ (i : ι) (δ : Derivation Ck K K),
      D (evalAt D hD δ (ω i)) = evalAt D hD ⁅derivationOf D hD, δ⁆ (ω i))
    (hconst : ∀ c : ι → Ck, (∑ i, (c i : K) • ω i = 0) → ∀ i, c i = 0) :
    LinearIndependent K ω := by
  classical
  by_contra hli
  rw [Fintype.linearIndependent_iff] at hli
  push Not at hli
  obtain ⟨g, hgsum, ⟨i₀, hgi₀⟩⟩ := hli
  let P : ℕ → Prop := fun k => ∃ h : ι → K,
    (∑ i, h i • ω i = 0) ∧ (∃ i, h i ≠ 0) ∧
      (Finset.univ.filter (fun i => h i ≠ 0)).card = k
  have hP : P (Finset.univ.filter (fun i => g i ≠ 0)).card :=
    ⟨g, hgsum, ⟨i₀, hgi₀⟩, rfl⟩
  have hexP : ∃ n, P n := ⟨_, hP⟩
  set k₀ := Nat.find hexP with hk₀
  obtain ⟨h, hhsum, ⟨j, hj⟩, hhcard⟩ := Nat.find_spec hexP
  have hmin : ∀ m < k₀, ¬ P m := fun m hm => Nat.find_min hexP hm
  let g' : ι → K := fun i => h i / h j
  have hsum' : ∑ i, g' i • ω i = 0 := by
    have hscaled : ∑ i, g' i • ω i = (h j)⁻¹ • ∑ i, h i • ω i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      change h i / h j = (h j)⁻¹ * h i
      rw [div_eq_mul_inv, mul_comm]
    rw [hscaled, hhsum, smul_zero]
  have hsuppeq : Finset.univ.filter (fun i => g' i ≠ 0) =
      Finset.univ.filter (fun i => h i ≠ 0) := by
    apply Finset.filter_congr
    intro i _
    rw [div_ne_zero_iff]
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, hj⟩⟩
  have hgj : g' j = 1 := by
    show h j / h j = 1
    exact div_self hj
  have hder' : ∑ i, D (g' i) • ω i = 0 :=
    sum_deriv_smul_eq_zero D hD ω hcartan g' hsum'
  have hsub : Finset.univ.filter (fun i => D (g' i) ≠ 0) ⊆
      Finset.univ.filter (fun i => g' i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hzero
    exact hi (by rw [hzero, hD.map_zero])
  have hmemj : j ∈ Finset.univ.filter (fun i => g' i ≠ 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hgj]
    exact one_ne_zero
  have hnotj : j ∉ Finset.univ.filter (fun i => D (g' i) ≠ 0) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    rw [hgj, hD.map_one]
  have hcardlt : (Finset.univ.filter (fun i => D (g' i) ≠ 0)).card <
      (Finset.univ.filter (fun i => g' i ≠ 0)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    exact hnotj (heq ▸ hmemj)
  rw [hsuppeq, hhcard] at hcardlt
  by_cases hex : ∃ i, D (g' i) ≠ 0
  · obtain ⟨i, hi⟩ := hex
    exact hmin _ hcardlt ⟨fun i => D (g' i), hder', ⟨i, hi⟩, rfl⟩
  · push Not at hex
    let c : ι → Ck := fun i => ⟨g' i, hex i⟩
    have hcrel : ∑ i, (c i : K) • ω i = 0 := hsum'
    have hall := hconst c hcrel
    have hzero : g' j = 0 := by
      have := congrArg Subtype.val (hall j)
      simpa [c] using this
    rw [hgj] at hzero
    exact one_ne_zero hzero

/-! ## 配对形式的线性无关与维数下界 -/

variable (x : ι → K) (y : ι → Kˣ)

/-- 一个非零整数向量对应的检测行及构造它的全部数据。 -/
structure RowData (a : ι → ℤ) where
  /-- 超越基 -/
  B : Set ↥(AxModel.coordField D hD x y)
  /-- 超越基判定 -/
  hB : IsTranscendenceBasis Ck ((↑) : B → ↥(AxModel.coordField D hD x y))
  /-- 乘积元落在超越基中 -/
  hw : AxModel.prodW D hD x y a ∈ B
  /-- 检测行 -/
  r : ι → ℤ
  /-- 检测：`a · r = [E : F]` -/
  detects : ∑ i, a i * r i =
    (Module.finrank
      ↥(AxModel.topField D hD x y B (AxModel.prodW D hD x y a))
      ↥(AxModel.coordField D hD x y) : ℤ)
  /-- 检测非平凡 -/
  finrank_ne :
    (Module.finrank
      ↥(AxModel.topField D hD x y B (AxModel.prodW D hD x y a))
      ↥(AxModel.coordField D hD x y) : ℤ) ≠ 0
  /-- 消去常系数关系 -/
  annihilates : ∀ c : ι → Ck,
    (∑ i, (c i : K) • pairingForm D hD (x i) (y i) = 0) →
    ∑ i, c i * (r i : Ck) = 0

/-- 由原题数据构造检测行。 -/
theorem exists_rowData (a : ι → ℤ) (ha : a ≠ 0)
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0) :
    Nonempty (RowData D hD x y a) := by
  obtain ⟨B, hB, hw, r, hdet, hne, hann⟩ :=
    AxRowRelation.exists_row_detecting_and_annihilating D hD x y a ha hind
  exact ⟨⟨B, hB, hw, r, hdet, hne, hann⟩⟩

/-- 为每个非零整数向量选取一个检测行。 -/
noncomputable def chosenRowData
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0)
    (a : {a : ι → ℤ // a ≠ 0}) : RowData D hD x y a.1 :=
  Classical.choice (exists_rowData D hD x y a.1 a.2 hind)

/-- **配对形式 `K`-线性无关**：常系数无关由检测行给出，任意系数关系由最小支撑下降消去。 -/
theorem pairingForm_linearIndependent
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0)
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K)) :
    LinearIndependent K (fun i => pairingForm D hD (x i) (y i)) := by
  refine linearIndependent_of_cartan D hD
    (fun i => pairingForm D hD (x i) (y i)) ?_ ?_
  · intro i δ
    exact deriv_evalAt_pairingForm D hD (hpair i) δ
  · intro c hrel
    let row : {a : ι → ℤ // a ≠ 0} → (ι → ℤ) :=
      fun a => (chosenRowData D hD x y hind a).r
    have hdet : ∀ a, ∑ i, a.1 i * row a i ≠ 0 := by
      intro a
      have h := (chosenRowData D hD x y hind a).detects
      rw [h]
      exact (chosenRowData D hD x y hind a).finrank_ne
    have hann : ∀ a, ∑ i, c i * (row a i : Ck) = 0 :=
      fun a => (chosenRowData D hD x y hind a).annihilates c hrel
    exact AxRowSpan.constant_relation_free D hD c row hdet hann

/-- 坐标域上的配对形式沿 `E → K` 的 Kähler 映射正好是原字段上的配对形式。 -/
theorem coordPairingForm_map (i : ι) :
    KaehlerDifferential.map Ck Ck ↥(AxModel.coordField D hD x y) K
      (AxRowRelation.coordPairingForm D hD x y i) =
    pairingForm D hD (x i) (y i) := by
  unfold AxRowRelation.coordPairingForm pairingForm logForm
  rw [map_sub, map_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
  rfl

/-- **坐标域上的配对形式 `E`-线性无关**：由 `K`-线性无关经 Kähler 映射拉回。 -/
theorem coordPairingForm_linearIndependent
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0)
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K)) :
    LinearIndependent ↥(AxModel.coordField D hD x y)
      (fun i => AxRowRelation.coordPairingForm D hD x y i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro h hsum
  have hK := pairingForm_linearIndependent D hD x y hind hpair
  rw [Fintype.linearIndependent_iff] at hK
  have hmapped : ∑ i, algebraMap ↥(AxModel.coordField D hD x y) K (h i) •
      pairingForm D hD (x i) (y i) = 0 := by
    have hmap := congrArg
      (KaehlerDifferential.map Ck Ck ↥(AxModel.coordField D hD x y) K) hsum
    rw [map_zero, map_sum] at hmap
    rw [← hmap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, coordPairingForm_map]
    rfl
  have hall := hK (fun i => algebraMap ↥(AxModel.coordField D hD x y) K (h i)) hmapped
  intro i
  exact (algebraMap ↥(AxModel.coordField D hD x y) K).injective (hall i)

/-! ## 坐标域 Kähler 模的维数下界 -/

/-- 任意 `K`-值导子在坐标域配对形式上的取值。 -/
theorem lift_coordPairingForm_K
    (δ : Derivation Ck ↥(AxModel.coordField D hD x y) K) (i : ι) :
    Derivation.liftKaehlerDifferential δ (AxRowRelation.coordPairingForm D hD x y i) =
      ((⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩ :
        ↥(AxModel.coordField D hD x y))⁻¹) •
          δ ⟨(y i : K), AxModel.mem_coordField_y D hD x y i⟩
      - δ ⟨x i, AxModel.mem_coordField_x D hD x y i⟩ := by
  unfold AxRowRelation.coordPairingForm
  rw [map_sub, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D]

/-- 原导子限制为坐标域上的 `C`-导子，取值于 `K`。 -/
noncomputable def restrictDerivation :
    Derivation Ck ↥(AxModel.coordField D hD x y) K where
  toFun a := D (a : K)
  map_add' a b := by
    change D ((a : K) + (b : K)) = D (a : K) + D (b : K)
    rw [hD.map_add]
  map_smul' c a := by
    change D ((c : K) * (a : K)) = (c : K) * D (a : K)
    rw [hD.map_mul, c.2, zero_mul, zero_add]
  map_one_eq_zero' := by
    change D (1 : K) = 0
    exact hD.map_one
  leibniz' a b := by
    change D ((a : K) * (b : K)) = (a : K) * D (b : K) + (b : K) * D (a : K)
    rw [hD.map_mul]
    ring

/-- 配对形式在限制导子下的求值为零。 -/
theorem restrictDerivation_coordPairingForm
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K)) (i : ι) :
    Derivation.liftKaehlerDifferential (restrictDerivation D hD x y)
      (AxRowRelation.coordPairingForm D hD x y i) = 0 := by
  rw [lift_coordPairingForm_K]
  change ((y i : K))⁻¹ * D (y i : K) - D (x i) = 0
  rw [hpair i, div_eq_mul_inv]
  ring

/-- **坐标域 Kähler 模的维数下界**：`n` 个独立配对形式与一个非零 `dxᵢ`
一起给出 `dim_E Ω(E⁄C) ≥ n + 1`。 -/
theorem finrank_coordKaehler_ge_card_add_one
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0)
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K))
    (hDx : ∃ i, D (x i) ≠ 0)
    [Module.Finite ↥(AxModel.coordField D hD x y)
      (KaehlerDifferential Ck ↥(AxModel.coordField D hD x y))] :
    Fintype.card ι + 1 ≤ Module.finrank ↥(AxModel.coordField D hD x y)
      (KaehlerDifferential Ck ↥(AxModel.coordField D hD x y)) := by
  classical
  let A := ↥(AxModel.coordField D hD x y)
  let ω : ι → KaehlerDifferential Ck A :=
    fun i => AxRowRelation.coordPairingForm D hD x y i
  obtain ⟨i₁, hi₁⟩ := hDx
  let dx : KaehlerDifferential Ck A :=
    KaehlerDifferential.D Ck A ⟨x i₁, AxModel.mem_coordField_x D hD x y i₁⟩
  let v : Option ι → KaehlerDifferential Ck A :=
    fun o => o.elim dx ω
  have hindep : LinearIndependent A v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fintype.sum_option] at hc
    let L := Derivation.liftKaehlerDifferential (restrictDerivation D hD x y)
    have hL : L (∑ i, c (some i) • ω i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul, restrictDerivation_coordPairingForm D hD x y hpair i, smul_zero]
    have hLdx : L dx = D (x i₁) := by
      change Derivation.liftKaehlerDifferential (restrictDerivation D hD x y)
        (KaehlerDifferential.D Ck A ⟨x i₁, AxModel.mem_coordField_x D hD x y i₁⟩) = D (x i₁)
      rw [Derivation.liftKaehlerDifferential_comp_D]
      rfl
    have hc₀ : c none = 0 := by
      have h := congrArg L hc
      rw [map_add, map_sum, map_zero] at h
      have hvsome : ∀ i, v (some i) = ω i := fun i => rfl
      simp only [hvsome] at h
      have hLsum : ∑ i, L (c (some i) • ω i) = 0 := by
        rw [← map_sum, hL]
      rw [hLsum, add_zero] at h
      have hvnone : v none = dx := rfl
      rw [hvnone, map_smul, hLdx] at h
      have h' : ((c none : K)) * D (x i₁) = 0 := by
        simpa [Algebra.smul_def] using h
      exact (algebraMap A K).injective ((mul_eq_zero.mp h').resolve_right hi₁)
    intro o
    cases o with
    | none => exact hc₀
    | some i =>
        have hcrel : ∑ i, c (some i) • ω i = 0 := by
          have hc' : ∑ i, c (some i) • v (some i) = 0 := by
            simpa [hc₀] using hc
          simpa [v] using hc'
        have hK := coordPairingForm_linearIndependent D hD x y hind hpair
        rw [Fintype.linearIndependent_iff] at hK
        exact hK (fun i => c (some i)) hcrel i
  have hspan : Module.finrank A (Submodule.span A (Set.range v)) = Fintype.card ι + 1 := by
    rw [finrank_span_eq_card hindep]
    simp [Fintype.card_option]
  calc Fintype.card ι + 1 = Module.finrank A (Submodule.span A (Set.range v)) := hspan.symm
    _ ≤ Module.finrank A (KaehlerDifferential Ck A) := Submodule.finrank_le _

/-- **维数下界**：`n` 个独立配对形式落在求值核中，另有非零 `Dxᵢ`，
故 `dim_K Ω(K⁄C) ≥ n + 1`。 -/
theorem finrank_kaehler_ge_card_add_one
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0)
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K))
    (hDx : ∃ i, D (x i) ≠ 0)
    [Module.Finite K (Kaehler D hD)] :
    Fintype.card ι + 1 ≤ Module.finrank K (Kaehler D hD) := by
  let Y : ι → realizableUnits D hD := fun i =>
    ⟨y i, mem_realizableUnits.mpr
      ⟨x i, by rw [AxN2Rank.unitLogDeriv_eq_div]; exact hpair i⟩⟩
  have hpair' : ∀ i, D (x i) = unitLogDeriv D (Y i : Kˣ) := by
    intro i
    rw [AxN2Rank.unitLogDeriv_eq_div]
    exact hpair i
  have hIndep : LogFormsIndependent D hD x Y := by
    simpa [LogFormsIndependent] using
      pairingForm_linearIndependent D hD x y hind hpair
  exact finrank_kaehler_ge_card_add_one_of_independent D hD x Y hpair' hIndep hDx

end AxLogIndependence

end FormalDerivativeSchanuel
