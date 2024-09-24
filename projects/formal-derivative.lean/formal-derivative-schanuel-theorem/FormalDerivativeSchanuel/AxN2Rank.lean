import FormalDerivativeSchanuel.AxN2Forms
import FormalDerivativeSchanuel.RelationLattice

/-!
# `n = 2` 第二块：乘法关系与常系数形式关系（B3-2 两侧）

本文件处理常系数形式关系

```
c₁ • ω₁ + c₂ • ω₂ = 0,     c₁, c₂ ∈ C,
```

的两个方向。

**可证方向**（`sum_smul_pairingForm_eq_zero_of_prod_mem_constant`）：
若整数向量 `m` 给出乘法关系 `∏ yᵢ^{mᵢ} ∈ C`，则配对判据
（`relation_iff_of_units`）说明 `∑ mᵢxᵢ ∈ C`，于是

```
∑ mᵢ ωᵢ = dlog(∏ yᵢ^{mᵢ}) − d(∑ mᵢxᵢ) = 0 − 0 = 0.
```

也就是说，形式关系空间至少包含关系格的像。

**赋值秩二核心**（`exists_int_orthogonal_of_constant_orthogonal`）：
设 `r i = (vᵢ(y₁), vᵢ(y₂))` 是各素除子处的整数赋值行。若存在非零常系数
`(c₁, c₂)` 与所有行正交，则任意两行必平行；取一个非零行即得非零整数向量
`(a, b)` 与所有行正交。这是“常系数关系 ⇒ 整数关系”的纯线性代数部分。

**剩余接口**（`constant_relation_free_of_valuation_rows`）：
把几何部分（留数公式：常系数形式关系给出所有赋值行的正交；
除子原理：与所有赋值行正交迫使 `y₁^a y₂^b ∈ C`）显式列为假设，
再由乘法独立性排除常系数关系。这正是 mathlib 目前缺少的
“正规射影模型 + 素除子留数”层；本文件不把它伪装成已证内容。
-/

set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormalDerivativeSchanuel

namespace AxN2Rank

open FormalDerivative
open AxN2Forms

variable {K : Type*} [Field K] [CharZero K]
variable (D : K → K) (hD : IsDerivation D)

local notation "Ck" => constantSubfield D hD

/-! ## 求值与常数的基本性质 -/

/-- 导子杀死常数的元素。 -/
theorem derivation_apply_eq_zero_of_mem_constant (δ : Derivation Ck K K) {c : K}
    (hc : c ∈ Ck) : δ c = 0 := by
  rw [show c = algebraMap Ck K ⟨c, hc⟩ from rfl]
  exact Derivation.map_algebraMap δ ⟨c, hc⟩

/-- 常数值单位的对数形式为零。 -/
theorem logForm_eq_zero_of_mem_constant {u : Kˣ} (hu : (u : K) ∈ Ck) :
    logForm D hD u = 0 := by
  apply kaehler_eq_zero_of_eval_eq_zero D hD
  intro δ
  rw [evalAt_logForm, derivation_apply_eq_zero_of_mem_constant D hD δ hu, zero_div]

/-- 对数形式在单位乘法下可加。 -/
theorem logForm_mul (u v : Kˣ) :
    logForm D hD (u * v) = logForm D hD u + logForm D hD v := by
  have hzero : logForm D hD (u * v) - (logForm D hD u + logForm D hD v) = 0 := by
    apply kaehler_eq_zero_of_eval_eq_zero D hD
    intro δ
    rw [map_sub, map_add, evalAt_logForm, evalAt_logForm, evalAt_logForm]
    change δ ((u : K) * (v : K)) / ((u : K) * (v : K)) -
      (δ (u : K) / (u : K) + δ (v : K) / (v : K)) = 0
    rw [Derivation.leibniz δ]
    simp only [smul_eq_mul]
    field_simp [u.ne_zero, v.ne_zero]
    ring
  exact sub_eq_zero.mp hzero

/-- 单位 1 的对数形式为零。 -/
theorem logForm_one : logForm D hD (1 : Kˣ) = 0 :=
  logForm_eq_zero_of_mem_constant D hD
    (by simp : ((1 : Kˣ) : K) ∈ Ck)

/-- 逆单位的对数形式取负。 -/
theorem logForm_inv (u : Kˣ) : logForm D hD u⁻¹ = -logForm D hD u := by
  have h := logForm_mul D hD u u⁻¹
  rw [mul_inv_cancel, logForm_one] at h
  exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using h.symm)

/-- 对数形式在整数幂下按整数倍变化。 -/
theorem logForm_zpow (u : Kˣ) (n : ℤ) :
    logForm D hD (u ^ n) = n • logForm D hD u := by
  induction n using Int.induction_on with
  | zero => simpa using logForm_one D hD
  | succ n ih =>
      rw [zpow_add_one, logForm_mul, ih, add_zsmul, one_zsmul]
  | pred n ih =>
      rw [zpow_sub_one u (-↑n), logForm_mul, ih, logForm_inv, sub_zsmul, one_zsmul]

/-- 单位对数导数与分式写法一致。 -/
theorem unitLogDeriv_eq_div (u : Kˣ) :
    unitLogDeriv D u = D (u : K) / (u : K) := by
  unfold unitLogDeriv derivationLog
  rw [div_eq_mul_inv, Units.val_inv_eq_inv_val]

/-! ## 乘法关系 ⇒ 形式关系 -/

/-- 有限乘积的对数形式等于各因子对数形式的整数线性组合。 -/
theorem logForm_prod {ι : Type*} [Fintype ι] (y : ι → Kˣ) (m : ι → ℤ) :
    logForm D hD (∏ i, y i ^ m i) = ∑ i, m i • logForm D hD (y i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using logForm_one D hD
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, logForm_mul, logForm_zpow, ih]

/-- **乘法关系 ⇒ 形式关系**：若 `∏ yᵢ^{mᵢ} ∈ C`，则 `∑ mᵢωᵢ = 0`。 -/
theorem sum_smul_pairingForm_eq_zero_of_prod_mem_constant
    {ι : Type*} [Fintype ι] (x : ι → K) (y : ι → Kˣ)
    (hpair : ∀ i, D (x i) = D (y i : K) / (y i : K))
    (m : ι → ℤ)
    (hconst : (((∏ i, y i ^ m i : Kˣ) : K) ∈ Ck)) :
    ∑ i, m i • pairingForm D hD (x i) (y i) = 0 := by
  classical
  have hlog : ∑ i, m i • logForm D hD (y i) = logForm D hD (∏ i, y i ^ m i) :=
    (logForm_prod D hD y m).symm
  have hlog0 : logForm D hD (∏ i, y i ^ m i) = 0 :=
    logForm_eq_zero_of_mem_constant D hD hconst
  have hpair' : ∀ i, D (x i) = unitLogDeriv D (y i) := fun i => by
    rw [unitLogDeriv_eq_div]
    exact hpair i
  have hy : ∀ i, y i ∈ realizableUnits D hD := fun i => ⟨x i, hpair' i⟩
  have hconst_sub : (((∏ i, y i ^ m i : Kˣ) : K) ∈ constantSubgroup D hD) :=
    mem_constantSubgroup.mpr (mem_constantSubfield.mp hconst)
  have hsum : (∑ i, m i • x i) ∈ constantSubgroup D hD :=
    (relation_iff_of_units D hD x y hy hpair' m).mpr hconst_sub
  have hsumC : (∑ i, m i • x i) ∈ Ck := mem_constantSubfield.mpr (mem_constantSubgroup.mp hsum)
  have hd : ∑ i, m i • KaehlerDifferential.D Ck K (x i) =
      KaehlerDifferential.D Ck K (∑ i, m i • x i) := by
    have hstep : (∑ i, m i • KaehlerDifferential.D Ck K (x i)) =
        ∑ i, KaehlerDifferential.D Ck K (m i • x i) :=
      Finset.sum_congr rfl fun i _ => (map_zsmul (KaehlerDifferential.D Ck K) (m i) (x i)).symm
    rw [hstep, map_sum]
  have hdz : KaehlerDifferential.D Ck K (∑ i, m i • x i) = 0 := by
    rw [show (∑ i, m i • x i) = algebraMap Ck K ⟨_, hsumC⟩ from rfl]
    exact Derivation.map_algebraMap _ _
  have hsplit : ∑ i, m i • pairingForm D hD (x i) (y i) =
      (∑ i, m i • logForm D hD (y i)) -
        ∑ i, m i • KaehlerDifferential.D Ck K (x i) := by
    simp only [pairingForm, smul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hlog, hlog0, hd, hdz, sub_zero]

/-! ## 赋值秩二：常系数关系的整数化 -/

/-- 赋值行的秩二维核心。若非零常系数向量与所有整数行正交，则存在非零整数向量
与所有行正交。 -/
theorem exists_int_orthogonal_of_constant_orthogonal
    {C : Type*} [Field C] [CharZero C]
    {ι : Type*} (r : ι → ℤ × ℤ) (c₁ c₂ : C)
    (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (h : ∀ i, c₁ * ((r i).1 : C) + c₂ * ((r i).2 : C) = 0) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ i, a * (r i).1 + b * (r i).2 = 0 := by
  classical
  -- 任意两行必平行，否则两行方程迫使 `c₁ = c₂ = 0`。
  have hpar : ∀ i j, (r i).1 * (r j).2 = (r j).1 * (r i).2 := by
    intro i j
    by_contra hne
    have hdet : ((r i).1 * (r j).2 - (r j).1 * (r i).2 : ℤ) ≠ 0 := sub_ne_zero.mpr hne
    have hdetC : (((r i).1 * (r j).2 - (r j).1 * (r i).2 : ℤ) : C) ≠ 0 :=
      Int.cast_ne_zero.mpr hdet
    have hdetC' : ((r i).1 : C) * ((r j).2 : C) - ((r j).1 : C) * ((r i).2 : C) ≠ 0 := by
      push_cast at hdetC ⊢
      exact hdetC
    have hc₁ : c₁ = 0 := by
      have hzero : c₁ * (((r i).1 : C) * ((r j).2 : C) -
          ((r j).1 : C) * ((r i).2 : C)) = 0 := by
        linear_combination ((r j).2 : C) * h i - ((r i).2 : C) * h j
      exact (mul_eq_zero.mp hzero).resolve_right hdetC'
    have hc₂ : c₂ = 0 := by
      have hzero : c₂ * (((r i).1 : C) * ((r j).2 : C) -
          ((r j).1 : C) * ((r i).2 : C)) = 0 := by
        linear_combination ((r i).1 : C) * h j - ((r j).1 : C) * h i
      exact (mul_eq_zero.mp hzero).resolve_right hdetC'
    rcases hc with hc | hc
    · exact hc hc₁
    · exact hc hc₂
  by_cases hex : ∃ i, r i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    refine ⟨-(r i₀).2, (r i₀).1, ?_, ?_⟩
    · by_contra hzero
      push Not at hzero
      have h1 : (r i₀).2 = 0 := by omega
      have h2 : (r i₀).1 = 0 := by
        simpa using hzero.2
      exact hi₀ (by ext <;> assumption)
    · intro j
      have hp := hpar i₀ j
      calc -(r i₀).2 * (r j).1 + (r i₀).1 * (r j).2
          = (r i₀).1 * (r j).2 - (r j).1 * (r i₀).2 := by ring
        _ = 0 := by rw [hp]; ring
  · push Not at hex
    exact ⟨1, 0, Or.inl one_ne_zero, fun j => by simp [hex j]⟩

/-! ## 除子接口与常系数关系的排除 -/

/-- **赋值秩二（B3-2，除子接口）**。

`r i = (vᵢ(y₁), vᵢ(y₂))` 是素除子处的整数赋值行。假设：

* `hres`：常系数形式关系在所有素除子处给出留数等式；
* `hdiv`：与所有赋值行正交的整数向量使 `y₁^a y₂^b` 为常数；
* `hind`：`y₁, y₂` 模 `C^×` 乘法独立；

则不存在非零常系数形式关系。 -/
theorem constant_relation_free_of_valuation_rows
    {x₁ x₂ : K} {y₁ y₂ : Kˣ}
    (_hpair₁ : D x₁ = D (y₁ : K) / (y₁ : K))
    (_hpair₂ : D x₂ = D (y₂ : K) / (y₂ : K))
    {ι : Type*} (r : ι → ℤ × ℤ)
    (hres : ∀ c₁ c₂ : Ck,
      (c₁ : K) • pairingForm D hD x₁ y₁ + (c₂ : K) • pairingForm D hD x₂ y₂ = 0 →
        ∀ i, c₁ * ((r i).1 : Ck) + c₂ * ((r i).2 : Ck) = 0)
    (hdiv : ∀ a b : ℤ, (∀ i, a * (r i).1 + b * (r i).2 = 0) →
      ((y₁ : K) ^ a * (y₂ : K) ^ b) ∈ Ck)
    (hind : ∀ a b : ℤ, ((y₁ : K) ^ a * (y₂ : K) ^ b) ∈ Ck →
      a = 0 ∧ b = 0)
    (c₁ c₂ : Ck)
    (hrel : (c₁ : K) • pairingForm D hD x₁ y₁ +
      (c₂ : K) • pairingForm D hD x₂ y₂ = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  haveI : CharZero Ck :=
    ⟨fun a b h => Nat.cast_injective (congrArg Subtype.val h)⟩
  by_contra hne
  obtain ⟨a, b, hab, hrow⟩ :=
    exists_int_orthogonal_of_constant_orthogonal r c₁ c₂ (not_and_or.mp hne)
      (hres c₁ c₂ hrel)
  obtain ⟨ha, hb⟩ := hind a b (hdiv a b hrow)
  rcases hab with ha' | hb'
  · exact ha' ha
  · exact hb' hb

/-! ## 两条配对形式的线性独立 -/

/-- 两条配对形式线性独立：由常系数下降（B3-1）与“无常数关系”（B3-2）合成。 -/
theorem pairingForm_pair_linearIndependent_of_constant_relation_free
    {x₁ x₂ : K} {y₁ y₂ : Kˣ}
    (hpair₁ : D x₁ = D (y₁ : K) / (y₁ : K))
    (hpair₂ : D x₂ = D (y₂ : K) / (y₂ : K))
    (hconst : ∀ c₁ c₂ : Ck,
      (c₁ : K) • pairingForm D hD x₁ y₁ + (c₂ : K) • pairingForm D hD x₂ y₂ = 0 →
        c₁ = 0 ∧ c₂ = 0) :
    LinearIndependent K ![pairingForm D hD x₁ y₁, pairingForm D hD x₂ y₂] := by
  have hω₁ : pairingForm D hD x₁ y₁ ≠ 0 := by
    intro hzero
    have hc := hconst 1 0 (by rw [hzero]; simp)
    exact one_ne_zero hc.1
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hrel : g 0 • pairingForm D hD x₁ y₁ +
      g 1 • pairingForm D hD x₂ y₂ = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hω₂ne : pairingForm D hD x₂ y₂ ≠ 0 := by
    intro h0
    have hrel0 : ((0 : Ck) : K) • pairingForm D hD x₁ y₁ +
        ((1 : Ck) : K) • pairingForm D hD x₂ y₂ = 0 := by
      rw [h0]
      simp
    have hc := hconst 0 1 hrel0
    exact one_ne_zero hc.2
  fin_cases i
  · by_contra h0
    have h1ne : g 1 ≠ 0 := by
      intro h1
      rw [h1, zero_smul, add_zero] at hrel
      exact h0 ((smul_eq_zero.mp hrel).resolve_right hω₁)
    have hω₂ : pairingForm D hD x₂ y₂ =
        (-(g 0 / g 1)) • pairingForm D hD x₁ y₁ := by
      have hmul : g 1 • pairingForm D hD x₂ y₂ =
          g 1 • ((-(g 0 / g 1)) • pairingForm D hD x₁ y₁) := by
        rw [smul_smul, show g 1 * (-(g 0 / g 1)) = -g 0 by field_simp, neg_smul]
        exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hrel)
      have hsub : g 1 • (pairingForm D hD x₂ y₂ -
          (-(g 0 / g 1)) • pairingForm D hD x₁ y₁) = 0 := by
        rw [smul_sub, hmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h1ne)
    have hD0 : D (-(g 0 / g 1)) = 0 :=
      deriv_eq_zero_of_smul_eq D hD hpair₁ hpair₂ hω₂ hω₁
    have hmem : (-(g 0 / g 1)) ∈ Ck := mem_constantSubfield.mpr hD0
    have hrelc : ((-(g 0 / g 1)) : K) • pairingForm D hD x₁ y₁ +
        ((-1 : Ck) : K) • pairingForm D hD x₂ y₂ = 0 := by
      rw [hω₂]
      have hneg : ((-1 : Ck) : K) = -1 := rfl
      rw [hneg, neg_one_smul]
      abel
    have hneg : (-1 : Ck) = 0 :=
      (hconst ⟨-(g 0 / g 1), hmem⟩ (-1) hrelc).2
    exact neg_ne_zero.mpr one_ne_zero hneg
  · by_contra h1
    by_cases h0 : g 0 = 0
    · have hω₂0 : pairingForm D hD x₂ y₂ = 0 := by
        rw [h0, zero_smul, zero_add] at hrel
        exact (smul_eq_zero.mp hrel).resolve_left h1
      exact hω₂ne hω₂0
    · have hω₁' : pairingForm D hD x₁ y₁ =
          (-(g 1 / g 0)) • pairingForm D hD x₂ y₂ := by
        have hmul : g 0 • pairingForm D hD x₁ y₁ =
            g 0 • ((-(g 1 / g 0)) • pairingForm D hD x₂ y₂) := by
          rw [smul_smul, show g 0 * (-(g 1 / g 0)) = -g 1 by field_simp, neg_smul]
          exact eq_neg_iff_add_eq_zero.mpr hrel
        have hsub : g 0 • (pairingForm D hD x₁ y₁ -
            (-(g 1 / g 0)) • pairingForm D hD x₂ y₂) = 0 := by
          rw [smul_sub, hmul, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left h0)
      have hD1 : D (-(g 1 / g 0)) = 0 :=
        deriv_eq_zero_of_smul_eq D hD hpair₂ hpair₁ hω₁' hω₂ne
      have hmem2 : (-(-(g 1 / g 0))) ∈ Ck :=
        mem_constantSubfield.mpr (by rw [hD.map_neg, hD1, neg_zero])
      have hrelc : ((1 : Ck) : K) • pairingForm D hD x₁ y₁ +
          ((⟨-(-(g 1 / g 0)), hmem2⟩ : Ck) : K) •
            pairingForm D hD x₂ y₂ = 0 := by
        rw [hω₁']
        have hone : ((1 : Ck) : K) = 1 := rfl
        have hcoef : ((⟨-(-(g 1 / g 0)), hmem2⟩ : Ck) : K) = -(-(g 1 / g 0)) := rfl
        rw [hone, hcoef, one_smul, ← add_smul,
          show -(g 1 / g 0) + (-(-(g 1 / g 0))) = 0 by ring, zero_smul]
      have hone : (1 : Ck) = 0 :=
        (hconst 1 ⟨-(-(g 1 / g 0)), hmem2⟩ hrelc).1
      exact one_ne_zero hone

end AxN2Rank

end FormalDerivativeSchanuel
