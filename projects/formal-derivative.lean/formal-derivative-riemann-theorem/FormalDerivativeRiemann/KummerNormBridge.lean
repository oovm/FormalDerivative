import FormalDerivativeRiemann.KummerEuler
import FormalDerivativeRiemann.KummerTrivialChar

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 点数桥：范数提升的扭特征双射（逻辑块 G5b）

G5a 已把 Euler 系数侧推广到任意乘法特征：
`Σ_{x∈K} φ(N_{K/k}(D(x))) = B_j(kummerRes φ D)`。

本文件补上另一半：扩域 `K/k` 上的扭特征和如何**沿范数**回到基域。

* `compNorm φ = φ ∘ N_{K/k}`：把 `φ : MulChar kˣ ℂ` 拉回为 `MulChar Kˣ ℂ`；
* `compNorm_pow`：拉回保持 `m` 阶扭条件；
* `compNorm_injective`：由 `FiniteField.unitsMap_norm_surjective` 得单射；
* `XmNormEquiv`：`m ∣ #kˣ`、`#K = #k^j` 时 `Xm k m ≃ Xm K m`
  （两边基数都是 `m`，`card_Xm`）；
* `sum_Xm_eq_sum_compNorm`：逐点恒等式
  `Σ_{ψ∈Xm K m} ψ(a) = Σ_{φ∈Xm k m} φ(N_{K/k} a)`（`a ≠ 0`）；
* `sum_charSumK_eq_sum_BQ`（主定理）：
  `Σ_{ψ∈Xm K m} Σ_{x∈K, D(x)≠0} ψ(D(x)) = Σ_{φ∈Xm k m} B_j(kummerRes φ D)`。

这给出 Kummer 覆盖逐层点数误差的 Euler 系数表达式：
`N_aff(K) − #K = Σ_{φ≠1} B_j(kummerRes φ D)`（点数装配见后续块）。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar
open scoped BigOperators

variable {k K : Type*} [Field k] [Fintype k] [DecidableEq k]
  [Field K] [Fintype K] [DecidableEq K] [Algebra k K] {m : ℕ}

/-! ## 范数拉回的扭特征 -/

/-- 范数诱导的单位群同态 `Kˣ → kˣ`。 -/
noncomputable def normUnitHom : Kˣ →* kˣ :=
  Units.map (Algebra.norm k : K →* k)

/-- 沿范数拉回乘法特征：`compNorm φ = φ ∘ N_{K/k}`。 -/
noncomputable def compNorm (φ : MulChar kˣ ℂ) : MulChar Kˣ ℂ where
  toMonoidHom := φ.toMonoidHom.comp normUnitHom
  map_nonunit' := fun u hu =>
    absurd (isUnit_iff_exists_inv.mpr ⟨u⁻¹, mul_inv_cancel u⟩) hu

/-- 拉回特征在单位上的取值。 -/
theorem compNorm_apply (φ : MulChar kˣ ℂ) (u : Kˣ) :
    compNorm φ u = φ (normUnitHom u) := rfl

/-- 拉回特征保持 `m` 阶扭条件。 -/
theorem compNorm_pow (φ : MulChar kˣ ℂ) (hφ : φ ^ m = 1) :
    ((compNorm φ : MulChar Kˣ ℂ)) ^ m = 1 := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · simp [hm0]
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply_coe, compNorm_apply,
    ← MulChar.pow_apply' φ hm.ne' (normUnitHom (u : Kˣ)), hφ]
  rw [MulChar.one_apply (R := kˣ) (x := normUnitHom (u : Kˣ))
      ⟨Units.mk (normUnitHom (u : Kˣ)) (normUnitHom (u : Kˣ))⁻¹
        (by group) (by group), rfl⟩,
    MulChar.one_apply_coe (R := Kˣ) u]

/-- **范数拉回是单射**（范数在单位群上满射）。 -/
theorem compNorm_injective :
    Function.Injective (fun φ : Xm k m =>
      (⟨compNorm φ.1, compNorm_pow φ.1 φ.2⟩ : Xm K m)) := by
  classical
  intro φ ψ h
  have h1 : (compNorm φ.1 : MulChar Kˣ ℂ) = compNorm ψ.1 := by
    exact congrArg (fun z : Xm K m => (z : MulChar Kˣ ℂ)) h
  apply Subtype.ext
  apply MulChar.ext'
  intro c
  obtain ⟨u, hu⟩ := FiniteField.unitsMap_norm_surjective k K c
  have hv : compNorm φ.1 u = compNorm ψ.1 u := by rw [h1]
  rw [compNorm_apply, compNorm_apply] at hv
  have hu' : normUnitHom u = c := hu
  rw [hu'] at hv
  exact hv

/-- 扩域的扭子群基数：`#(Xm K m) = m`（`m ∣ #kˣ`、`#K = #k^j`）。 -/
theorem card_Xm_of_card_pow {j : ℕ} (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m)
    (hcard : Fintype.card K = Fintype.card k ^ j) :
    Nat.card (Xm K m) = m := by
  apply card_Xm (F := K) _ hm0
  have hk1 : m ∣ Fintype.card k - 1 := by
    rw [← Fintype.card_units (α := k)]
    exact hm
  have hdvd : m ∣ Fintype.card k ^ j - 1 :=
    hk1.trans (sub_one_dvd_pow_sub_one (q := Fintype.card k)
      (le_of_lt Fintype.one_lt_card) j)
  calc m ∣ Fintype.card k ^ j - 1 := hdvd
    _ = Fintype.card K - 1 := by rw [← hcard]
    _ = Fintype.card Kˣ := (Fintype.card_units (α := K)).symm

/-- **扭子群的范数提升双射**：`Xm k m ≃ Xm K m`。 -/
noncomputable def XmNormEquiv (j : ℕ) (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m)
    (hcard : Fintype.card K = Fintype.card k ^ j) : Xm k m ≃ Xm K m :=
  Equiv.ofBijective
    (fun φ : Xm k m => (⟨compNorm φ.1, compNorm_pow φ.1 φ.2⟩ : Xm K m))
    (Fintype.bijective_iff_injective_and_card _ |>.mpr
      ⟨compNorm_injective, by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          card_Xm (F := k) hm hm0, card_Xm_of_card_pow (K := K) hm hm0 hcard]⟩)

/-- 双射在单位群特征上的显式取值。 -/
theorem XmNormEquiv_apply (j : ℕ) (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m)
    (hcard : Fintype.card K = Fintype.card k ^ j) (φ : Xm k m) :
    (XmNormEquiv (m := m) (k := k) (K := K) j hm hm0 hcard φ : MulChar Kˣ ℂ)
      = compNorm φ.1 := by
  simp [XmNormEquiv, Equiv.ofBijective_apply]

/-! ## 逐点与整体特征和桥 -/

/-- **逐点桥**：`a ≠ 0` 时 `Σ_{ψ∈Xm K m} ψ(a) = Σ_{φ∈Xm k m} φ(N_{K/k} a)`。 -/
theorem sum_Xm_eq_sum_compNorm {j : ℕ} (hm : m ∣ Fintype.card kˣ) (hm0 : 0 < m)
    (hcard : Fintype.card K = Fintype.card k ^ j) {a : K} (ha : a ≠ 0) :
    (∑ ψ : Xm K m, (ψ : MulChar Kˣ ℂ) (Units.mk0 a ha))
      = ∑ φ : Xm k m, kummerChar φ.1 (Algebra.norm k a) := by
  classical
  have hnormne : Algebra.norm k a ≠ 0 := (Algebra.norm_ne_zero_iff).mpr ha
  rw [← Equiv.sum_comp (XmNormEquiv (m := m) (k := k) (K := K) j hm hm0 hcard)
    (fun ψ : Xm K m => (ψ : MulChar Kˣ ℂ) (Units.mk0 a ha))]
  refine Finset.sum_congr rfl (fun φ _ => ?_)
  have happ : (XmNormEquiv (m := m) (k := k) (K := K) j hm hm0 hcard φ : MulChar Kˣ ℂ)
      = compNorm φ.1 :=
    XmNormEquiv_apply (m := m) (k := k) (K := K) j hm hm0 hcard φ
  rw [happ, compNorm_apply]
  have hmap : normUnitHom (Units.mk0 a ha) = Units.mk0 (Algebra.norm k a) hnormne := by
    ext
    rfl
  rw [hmap]
  exact (kummerChar_apply_unit φ.1 (Units.mk0 (Algebra.norm k a) hnormne)).symm

/-- 扭特征在一点处的取值（零处取零），避免求和项里出现依赖证明的 if。 -/
noncomputable def charAt (ψ : MulChar Kˣ ℂ) (a : K) : ℂ :=
  if h : a = 0 then 0 else ψ (Units.mk0 a h)

/-- **整体桥**：扩域上的扭特征迹和 = 基域的 Euler 系数和。 -/
theorem sum_charSumK_eq_sum_BQ (D : k[X]) {j : ℕ} (hm : m ∣ Fintype.card kˣ)
    (hm0 : 0 < m) (hj : 1 ≤ j) (hcard : Fintype.card K = Fintype.card k ^ j) :
    (∑ ψ : Xm K m, ∑ x : K, charAt ψ (aeval x D))
      = ∑ φ : Xm k m, BQ (kummerRes φ.1 D) j := by
  classical
  have hpoint : ∀ x : K,
      (∑ ψ : Xm K m, charAt ψ (aeval x D))
      = ∑ φ : Xm k m, kummerChar φ.1 (Algebra.norm k (aeval x D)) := by
    intro x
    by_cases hx : aeval x D = 0
    · have hz : ∀ ψ : Xm K m, charAt ψ (aeval x D) = 0 := by
        intro ψ
        unfold charAt
        rw [dif_pos hx]
      have hzR : ∀ φ : Xm k m, kummerChar φ.1 (Algebra.norm k (aeval x D)) = 0 := by
        intro φ
        rw [hx, Algebra.norm_zero, kummerChar_zero]
      simp only [hz, hzR, Finset.sum_const_zero]
    · have hp : ∀ ψ : Xm K m,
          charAt ψ (aeval x D) = (ψ : MulChar Kˣ ℂ) (Units.mk0 (aeval x D) hx) := by
        intro ψ
        unfold charAt
        rw [dif_neg hx]
      rw [Finset.sum_congr rfl (fun ψ _ => hp ψ)]
      exact sum_Xm_eq_sum_compNorm hm hm0 hcard hx
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun φ _ =>
    sum_kummerChar_norm_eq_BQ φ.1 D j hj hcard)

end Kummer
end FormalDerivativeRiemann
