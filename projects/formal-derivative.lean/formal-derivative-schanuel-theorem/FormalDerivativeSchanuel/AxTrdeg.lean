import FormalDerivativeSchanuel.AxStatements
import FormalDerivativeSchanuel.AxLogIndependence
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# 坐标域的超越次数下界：不依赖 `finrank Ω = trdeg` 的路线

目标：由 `n` 个独立配对形式与一个非零 `dxᵢ` 直接得到
`trdeg_C C(x,y) ≥ n+1`，绕开 mathlib 缺失的 Kähler–超越次数等式。

关键观察：对有限生成域扩张 `E⁄C`，任取超越基 `B`，`Ω(E⁄C)` 被 `{dt : t ∈ B}`
张成，故 `rank_E Ω(E⁄C) ≤ #B = trdeg_C E`。证明用导子而非维数：

1. 若张成不等于 `⊤`，取非零线性泛函 `φ` 在张成上为零；
2. 对应导子 `δ` 杀死 `B`，从而杀死 `F = C(B)`；
3. `δ` 是 `F`-导子且 `E⁄F` 代数（特征零故可分），故 `δ = 0`，与 `φ ≠ 0` 矛盾。

再对 `n` 个配对形式与 `dxᵢ` 的联合线性无关族用 `LinearIndependent.cardinal_le_rank`
和 `rank_span_le` 得 `n+1 ≤ trdeg_C E`。全程不需要 `Module.Finite Ω`，也不需要
`finrank Ω = trdeg`。
-/

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxTrdeg

open FormalDerivative
open Polynomial

universe u

/-! ## 导子在代数元上消失 -/

section General

variable {E : Type*} [Field E] [CharZero E]
variable {F : Type*} [Field F] [CharZero F] [Algebra F E]

/-- 杀死生成集的导子杀死整个生成子域。 -/
theorem deriv_eq_zero_of_kills_adjoin (δ : Derivation F E E) {B : Set E}
    (hB : ∀ b ∈ B, δ b = 0) :
    ∀ x ∈ IntermediateField.adjoin F B, δ x = 0 := by
  intro x hx
  exact IntermediateField.adjoin_induction (F) (motive := fun x _ => δ x = 0)
    (fun b hb => hB b hb)
    (fun c => Derivation.map_algebraMap δ c)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun x _ hx => by
      rw [Derivation.leibniz_inv, hx, smul_zero])
    (fun x y _ _ hx hy => by
      rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero])
    hx

/-- 在代数元上消失：`F`-导子被 `F` 上可分代数元的极小多项式强制为零。 -/
theorem deriv_eq_zero_of_isAlgebraic {G : Type*} [Field G] [CharZero G]
    [Algebra G E] (δ : Derivation G E E) {z : E} (hz : IsAlgebraic G z) :
    δ z = 0 := by
  let p := minpoly G z
  have hint : IsIntegral G z := hz.isIntegral
  have hsep : p.Separable := Irreducible.separable (minpoly.irreducible hint)
  have hderiv : Polynomial.aeval z (Polynomial.derivative p) ≠ 0 :=
    Polynomial.Separable.aeval_derivative_ne_zero hsep (minpoly.aeval G z)
  have hchain := Derivation.comp_aeval_eq z δ p
  rw [minpoly.aeval G z, map_zero] at hchain
  exact (smul_eq_zero.mp hchain.symm).resolve_left hderiv

/-- **Kähler 模被超越基的微分张成**：`rank_E Ω(E⁄F) ≤ #B = trdeg_F E`。 -/
theorem rank_kaehler_le_mk_of_isTranscendenceBasis {B : Set E}
    (hB : IsTranscendenceBasis F ((↑) : B → E)) :
    Module.rank E (KaehlerDifferential F E) ≤ Cardinal.mk B := by
  classical
  let f : B → KaehlerDifferential F E := fun b => KaehlerDifferential.D F E (b : E)
  let W : Submodule E (KaehlerDifferential F E) := Submodule.span E (Set.range f)
  have hW : W = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφne, hφker⟩ :=
      Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr hne)
    let e := KaehlerDifferential.linearMapEquivDerivation (R := F) (S := E) (M := E)
    let δ : Derivation F E E := e φ
    have hkillB : ∀ b ∈ B, δ b = 0 := by
      intro b hb
      have hmem : f ⟨b, hb⟩ ∈ W := Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
      have hφ0 : φ (f ⟨b, hb⟩) = 0 := by
        have := hφker hmem
        simpa using this
      change φ (KaehlerDifferential.D F E b) = 0
      exact hφ0
    let L := IntermediateField.adjoin F B
    have hkillL : ∀ x : L, δ (x : E) = 0 := by
      intro x
      exact deriv_eq_zero_of_kills_adjoin δ hkillB x x.2
    let δL : Derivation L E E :=
      { toFun := fun x => δ (x : E)
        map_add' := fun a b => by
          change δ ((a : E) + (b : E)) = δ (a : E) + δ (b : E)
          rw [map_add]
        map_smul' := fun a x => by
          have ha : δ (a : E) = 0 := hkillL a
          show δ ((a : E) * x) = (a : E) • δ x
          rw [Derivation.leibniz, ha, smul_zero, add_zero]
        map_one_eq_zero' := by
          change δ ((1 : L) : E) = 0
          simp
        leibniz' := fun a b => by
          change δ ((a : E) * (b : E)) = (a : E) • δ (b : E) + (b : E) • δ (a : E)
          exact Derivation.leibniz δ a b }
    have hzero : ∀ z : E, δ z = 0 := by
      intro z
      have hz : IsAlgebraic L z := by
        have h := hB.isAlgebraic_field (F := F) (E := E)
        rw [Subtype.range_val] at h
        exact h.isAlgebraic z
      exact deriv_eq_zero_of_isAlgebraic δL hz
    have hδ0 : δ = 0 := by
      ext z
      exact hzero z
    have hφ0 : φ = 0 := by
      have h := congrArg (KaehlerDifferential.linearMapEquivDerivation
        (R := F) (S := E) (M := E)).symm hδ0
      rw [map_zero] at h
      have heφ : e.symm δ = φ := by
        show e.symm (e φ) = φ
        exact LinearEquiv.symm_apply_apply e φ
      rwa [heφ] at h
    exact hφne hφ0
  calc Module.rank E (KaehlerDifferential F E) = Module.rank E W := by
        rw [hW]
        simp
    _ ≤ Cardinal.mk (Set.range f) := rank_span_le _
    _ ≤ Cardinal.mk B := Cardinal.mk_range_le

end General

/-! ## 坐标域：联合线性无关族与超越次数下界 -/

section Coord

variable {K : Type u} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)
variable {ι : Type u} [Fintype ι]
variable (x : ι → K) (y : ι → Kˣ)

local notation "Ck" => constantSubfield D hD

/-- `n` 个配对形式与一个非零 `dxᵢ` 的联合线性无关。 -/
theorem coordPairingForm_option_linearIndependent
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0)
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K))
    (i₁ : ι) (hi₁ : D (x i₁) ≠ 0) :
    LinearIndependent ↥(AxModel.coordField D hD x y)
      (fun o : Option ι => o.elim
        (KaehlerDifferential.D ↥Ck ↥(AxModel.coordField D hD x y)
          ⟨x i₁, AxModel.mem_coordField_x D hD x y i₁⟩)
        (fun i => AxRowRelation.coordPairingForm D hD x y i)) := by
  classical
  let A := ↥(AxModel.coordField D hD x y)
  let ω : ι → KaehlerDifferential ↥Ck A :=
    fun i => AxRowRelation.coordPairingForm D hD x y i
  let dx : KaehlerDifferential ↥Ck A :=
    KaehlerDifferential.D ↥Ck A ⟨x i₁, AxModel.mem_coordField_x D hD x y i₁⟩
  let v : Option ι → KaehlerDifferential ↥Ck A := fun o => o.elim dx ω
  show LinearIndependent A v
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_option] at hc
  let L := Derivation.liftKaehlerDifferential (AxLogIndependence.restrictDerivation D hD x y)
  have hL : L (∑ i, c (some i) • ω i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, AxLogIndependence.restrictDerivation_coordPairingForm D hD x y hpair i,
        smul_zero]
  have hLdx : L dx = D (x i₁) := by
    change Derivation.liftKaehlerDifferential (AxLogIndependence.restrictDerivation D hD x y)
      (KaehlerDifferential.D ↥Ck A ⟨x i₁, AxModel.mem_coordField_x D hD x y i₁⟩) = D (x i₁)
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
      have hK := AxLogIndependence.coordPairingForm_linearIndependent D hD x y hind hpair
      rw [Fintype.linearIndependent_iff] at hK
      exact hK (fun i => c (some i)) hcrel i

/-- **坐标域超越次数下界**：`trdeg_C C(x,y) ≥ n + 1`，不依赖 `finrank Ω = trdeg`。 -/
theorem trdeg_coordField_ge_card_add_one
    (hind : ∀ b : ι → ℤ, (∏ i, (y i : K) ^ b i) ∈ Ck → b = 0)
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K))
    (hDx : ∃ i, D (x i) ≠ 0) :
    (Fintype.card ι + 1 : Cardinal) ≤
      Algebra.trdeg ↥Ck ↥(AxModel.coordField D hD x y) := by
  classical
  obtain ⟨i₁, hi₁⟩ := hDx
  let A := ↥(AxModel.coordField D hD x y)
  let ω : ι → KaehlerDifferential ↥Ck A :=
    fun i => AxRowRelation.coordPairingForm D hD x y i
  let dx : KaehlerDifferential ↥Ck A :=
    KaehlerDifferential.D ↥Ck A ⟨x i₁, AxModel.mem_coordField_x D hD x y i₁⟩
  let v : Option ι → KaehlerDifferential ↥Ck A := fun o => o.elim dx ω
  have hLI : LinearIndependent A v :=
    coordPairingForm_option_linearIndependent D hD x y hind hpair i₁ hi₁
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis (R := ↥Ck) (A := A)
  have hcard := hLI.cardinal_le_rank
  have hrank := rank_kaehler_le_mk_of_isTranscendenceBasis (F := ↥Ck) (E := A) hB
  calc (Fintype.card ι + 1 : Cardinal) = Cardinal.mk (Option ι) := by
        simp [Fintype.card_option]
    _ ≤ Module.rank A (KaehlerDifferential ↥Ck A) := hcard
    _ ≤ Cardinal.mk B := hrank
    _ = Algebra.trdeg ↥Ck A := hB.cardinalMk_eq_trdeg

/-- **函数域 Schanuel（Ax–Schanuel，单导子特征零）**：冻结命题的真实证明。 -/
theorem axSchanuelSingle : AxSchanuelSingle.{u} := by
  intro K _ _ D hD n hn x y hdy hmod
  let ι := ULift.{u} (Fin n)
  let x' : ι → K := fun i => x i.down
  let y' : ι → Kˣ := fun i => y i.down
  have hdy' : ∀ i, D (y' i : K) = (y' i : K) * D (x' i) := fun i => hdy i.down
  have hmod' : ∀ q : ι → ℚ, (∑ i, q i • x' i) ∈ constantSubfield D hD → q = 0 := by
    intro q hq
    have hEq : (∑ i : ι, q i • x' i) = ∑ i : Fin n, q (ULift.up i) • x i :=
      (Fintype.sum_equiv Equiv.ulift.symm
        (fun i : Fin n => q (ULift.up i) • x i)
        (fun i : ι => q i • x' i) (fun i => rfl)).symm
    rw [hEq] at hq
    have hzero := hmod (fun i => q (ULift.up i)) hq
    funext i
    exact congrFun hzero i.down
  have hind' := multiplicative_independent_of_modConstant D hD x' y' hdy' hmod'
  haveI : Nonempty ι := ⟨ULift.up ⟨0, hn⟩⟩
  have hDx' := exists_deriv_ne_zero_of_modConstant D hD x' hmod'
  have hpair' : ∀ i, D (x' i) = D (y' i : K) / (y' i : K) := by
    intro i
    have hy : (y' i : K) ≠ 0 := (y' i).ne_zero
    rw [hdy' i]
    field_simp
  have htr := trdeg_coordField_ge_card_add_one D hD x' y' hind' hpair' hDx'
  have hfield : AxModel.coordField D hD x' y' = AxModel.coordField D hD x y := by
    unfold AxModel.coordField
    congr 1
    ext z
    simp only [Set.mem_union, Set.mem_range]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨i.down, rfl⟩
      · exact Or.inr ⟨i.down, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Or.inl ⟨ULift.up i, rfl⟩
      · exact Or.inr ⟨ULift.up i, rfl⟩
  have htr' : (n + 1 : Cardinal) ≤
      Algebra.trdeg ↥(constantSubfield D hD) ↥(AxModel.coordField D hD x y) := by
    rw [← hfield]
    simpa [ι, Fintype.card_fin] using htr
  simpa [AxModel.coordField] using htr'

end Coord

end AxTrdeg

end FormalDerivativeSchanuel
