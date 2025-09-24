import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import FormalDerivativeRiemann.KummerFiberCount

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 纤维的特征和恒等式（逻辑块 G3b）

`m ∣ q−1`、`0 < m` 时，对 `a ≠ 0`：

`#{y ∈ F : y^m = a} = Σ_{φ^m = 1} φ ⟨a, ha⟩`，求和遍历 `MulChar Fˣ ℂ` 的 `m` 阶扭子群。

路线（全部独立于曲线 RH）：

1. **子群再指标正交**（`sum_subgroup_eq_zero`）：子群 `K` 内若存在 `φ₀` 使
   `φ₀ a ≠ 1`，则 `Σ_{φ∈K} φ a = 0`（乘 `φ₀` 重排求和）。
2. **湮灭识别**（`mem_Xm_iff_trivial_on_H`）：`{φ : φ^m = 1}` = `H = range(powEnd m)`
   的湮灭子群（`mem_subgroupOrderIsoSubgroupMulChar_iff`）。
3. **计数**（`card_Xm`）：`|X_m| = |Fˣ ⧸ H| = m`。
4. **双湮灭**（`mem_range_powEnd_iff_forall_Xm`）：`a ∈ H ⟺ ∀ φ ∈ X_m, φ a = 1`
   （反方向用商群上特征分离元素）。
5. 与 G3a 的 `card_kummer_fiber` 合并。

注意：`MulChar F ℂ` 的逐点幂在 `0` 处破坏群结构（`χ(0)=0` 时 `χ^m(0)=0≠1`），
扭子群必须取在 `MulChar Fˣ ℂ` 上；`a = 0` 由 G3a 覆盖。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar QuotientGroup
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

noncomputable instance : Fintype (MulChar Fˣ ℂ) := Fintype.ofFinite _

/-- `m` 阶扭子群。 -/
def kummerSubgroup (F : Type*) [Field F] (m : ℕ) : Subgroup (MulChar Fˣ ℂ) where
  carrier := {φ | φ ^ m = 1}
  one_mem' := by rw [Set.mem_setOf_eq]; exact one_pow m
  mul_mem' := fun h₁ h₂ => by
    rw [Set.mem_setOf_eq, mul_pow, h₁, h₂, one_mul]
  inv_mem' := fun h => by rw [Set.mem_setOf_eq, inv_pow, h, inv_one]

abbrev Xm (F : Type*) [Field F] (m : ℕ) : Type _ := ↥(kummerSubgroup F m)

noncomputable instance : Fintype (Xm F m) :=
  Fintype.ofInjective (fun φ : Xm F m => (φ : MulChar Fˣ ℂ)) Subtype.coe_injective

/-- **子群再指标正交**：`φ₀ ∈ K`、`φ₀ a ≠ 1` ⇒ `Σ_{φ∈K} φ a = 0`。 -/
theorem sum_subgroup_eq_zero {K : Subgroup (MulChar Fˣ ℂ)} [Fintype K]
    {a : Fˣ} (φ₀ : K) (h₀ : (φ₀ : MulChar Fˣ ℂ) a ≠ 1) :
    ∑ φ : K, (φ : MulChar Fˣ ℂ) a = 0 := by
  classical
  have hmul : (φ₀ : MulChar Fˣ ℂ) a * ∑ φ : K, (φ : MulChar Fˣ ℂ) a =
      ∑ φ : K, (φ : MulChar Fˣ ℂ) a := by
    rw [Finset.mul_sum]
    have h1 : ∑ φ : K, (φ₀ : MulChar Fˣ ℂ) a * (φ : MulChar Fˣ ℂ) a =
        ∑ φ : K, ((φ₀ * φ : K) : MulChar Fˣ ℂ) a := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      exact (MulChar.mul_apply (φ₀ : MulChar Fˣ ℂ) (φ : MulChar Fˣ ℂ) a).symm
    rw [h1]
    have h2 : ∑ φ : K, ((φ₀ * φ : K) : MulChar Fˣ ℂ) a =
        ∑ φ : K, (φ : MulChar Fˣ ℂ) a := by
      exact Equiv.sum_comp (Equiv.mulLeft φ₀) (fun φ : K => ((φ : K) : MulChar Fˣ ℂ) a)
    rw [h2]
  exact eq_zero_of_mul_eq_self_left h₀ hmul

/-- `φ^m = 1` ⟺ `φ` 在所有 `m` 次幂上取 `1`。 -/
theorem mem_Xm_iff_trivial_on_H {φ : MulChar Fˣ ℂ} :
    φ ^ m = 1 ↔ ∀ y : Fˣ, φ (y ^ m) = 1 := by
  classical
  constructor
  · intro hφ y
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero]; exact map_one _
    · rw [map_pow, ← MulChar.pow_apply' _ (Nat.pos_iff_ne_zero.mp hm), hφ]
      exact MulChar.one_apply ⟨Units.mk y y⁻¹ (by group) (by group), rfl⟩
  · intro h
    apply MulChar.ext
    intro x
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [pow_zero]
    · rw [MulChar.pow_apply' _ (Nat.pos_iff_ne_zero.mp hm), ← map_pow, h x]
      exact (MulChar.one_apply (R := Fˣ) ⟨Units.mk x x⁻¹ (by group) (by group), rfl⟩).symm

/-- 像成员与幂像的桥接。 -/
private theorem forall_range_powEnd {φ : MulChar Fˣ ℂ} :
    (∀ x ∈ MonoidHom.range (powEnd (F := F) m), φ x = 1) ↔ ∀ y : Fˣ, φ (y ^ m) = 1 := by
  classical
  constructor
  · intro h y
    exact h _ ⟨y, rfl⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := hx
    rw [← hy, powEnd_apply]
    exact h y

/-- **扭子群计数**：`m ∣ #Fˣ`、`0 < m` 时 `#(Xm F m) = m`。 -/
theorem card_Xm (hm : m ∣ Fintype.card Fˣ) (hm0 : 0 < m) :
    Nat.card (Xm F m) = m := by
  classical
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣˣ) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ _
  obtain ⟨e⟩ := MulChar.mulEquiv_units Fˣ ℂ
  have h1 : Nat.card (Xm F m) = Nat.card {u : Fˣˣ | u ^ m = 1} := by
    refine Nat.card_congr ⟨fun φ => ⟨e φ.1, ?_⟩, fun u => ⟨e.symm u.1, ?_⟩,
      fun _ => Subtype.ext (e.symm_apply_apply _), fun _ => Subtype.ext (e.apply_symm_apply _)⟩
    · show (e φ.1) ^ m = 1
      rw [← map_pow, φ.2, map_one]
    · show (e.symm u.1) ^ m = 1
      rw [← map_pow, u.2, map_one]
  have h2 : Nat.card {u : Fˣˣ | u ^ m = 1} = Nat.card {z : Fˣ | z ^ m = 1} := by
    refine Nat.card_congr ⟨fun u => ⟨u.1.val, ?_⟩,
      fun z => ⟨Units.mk z.1 z.1⁻¹ (by group) (by group), ?_⟩, ?_, ?_⟩
    · have := congrArg (fun w : Fˣˣ => (w : Fˣ)) u.2
      simpa using this
    · exact Units.ext z.2
    · intro u; exact Subtype.ext (Units.ext rfl)
    · intro z; exact Subtype.ext rfl
  rw [h1, h2, card_ker_powEnd hm hm0]

/-- **双湮灭判据**：`a` 是 `m` 次幂 ⟺ `X_m` 中所有特征在 `a` 处取 `1`。 -/
theorem mem_range_powEnd_iff_forall_Xm (hm0 : 0 < m) (a : Fˣ) :
    (∃ b : Fˣ, b ^ m = a) ↔ ∀ φ : Xm F m, (φ : MulChar Fˣ ℂ) a = 1 := by
  classical
  haveI : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣˣ) :=
    IsSepClosed.hasEnoughRootsOfUnity ℂ _
  constructor
  · intro h φ
    obtain ⟨b, hb⟩ := h
    have hφ : (φ : MulChar Fˣ ℂ) ^ m = 1 := by simpa [kummerSubgroup] using φ.2
    have h1 : ((φ : MulChar Fˣ ℂ) b) ^ m = 1 := by
      rw [← MulChar.pow_apply' _ (Nat.pos_iff_ne_zero.mp hm0), hφ]
      exact MulChar.one_apply (R := Fˣ) ⟨Units.mk b b⁻¹ (by group) (by group), rfl⟩
    rwa [← map_pow, hb] at h1
  · intro h
    by_contra hn
    obtain ⟨ψ, hψ⟩ :=
      MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity
        (Fˣ ⧸ MonoidHom.range (powEnd (F := F) m)) ℂ
        (fun hh => hn (MonoidHom.mem_range.mp (QuotientGroup.eq_one_iff a |>.mp hh)))
    let φ₀ : MulChar Fˣ ℂ :=
      { toMonoidHom := ψ.comp (mk' (MonoidHom.range (powEnd (F := F) m))),
        map_nonunit' := fun x hx =>
          False.elim (hx ⟨Units.mk x x⁻¹ (by group) (by group), rfl⟩) }
    have hp : φ₀ ^ m = 1 := by
      apply MulChar.ext
      intro x
      rw [MulChar.pow_apply' _ (Nat.pos_iff_ne_zero.mp hm0), ← map_pow]
      show ψ (mk' (MonoidHom.range (powEnd (F := F) m)) (x ^ m)) = (1 : MulChar Fˣ ℂ) x
      have h1 : mk' (MonoidHom.range (powEnd (F := F) m)) (x ^ m) = 1 := by
        rw [← powEnd_apply]
        exact QuotientGroup.eq_one_iff (powEnd (F := F) m x) |>.mpr ⟨x, rfl⟩
      rw [h1, map_one]
      exact (MulChar.one_apply (R := Fˣ) ⟨Units.mk x x⁻¹ (by group) (by group), rfl⟩).symm
    have ha : φ₀ a ≠ 1 := by simpa [φ₀] using hψ
    exact ha (h ⟨φ₀, hp⟩)

/-- **Kummer 纤维的特征和恒等式**：`a ≠ 0` 时
`#{y : F | y^m = a} = Σ_{φ ∈ Xm} φ ⟨a, ha⟩`。 -/
theorem kummer_fiber_char_sum {hm : m ∣ Fintype.card Fˣ} (hm0 : 0 < m)
    {a : F} (ha : a ≠ 0) :
    (Nat.card {y : F | y ^ m = a} : ℂ) =
      ∑ φ : Xm F m, (φ : MulChar Fˣ ℂ) (Units.mk0 a ha) := by
  classical
  have hL : (Nat.card {y : F | y ^ m = a} : ℂ) =
      (if ∃ b : Fˣ, (b : F) ^ m = a then (m : ℂ) else 0) := by
    rw [card_kummer_fiber (by rwa [← Fintype.card_units]) hm0 a, if_neg ha]
    simp
  have hR : ∑ φ : Xm F m, (φ : MulChar Fˣ ℂ) (Units.mk0 a ha) =
      (if ∃ b : Fˣ, b ^ m = Units.mk0 a ha then (m : ℂ) else 0) := by
    by_cases h : ∃ b : Fˣ, b ^ m = Units.mk0 a ha
    · rw [if_pos h]
      have hsum : ∑ φ : Xm F m, (φ : MulChar Fˣ ℂ) (Units.mk0 a ha) =
          ∑ φ : Xm F m, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        exact (mem_range_powEnd_iff_forall_Xm hm0 (Units.mk0 a ha)).mp h φ
      rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, card_Xm hm hm0]
    · rw [if_neg h]
      -- 取 ψ 分离 ā，提升为 X_m 中元素（数据目标，用 Classical.choose）
      have hex : ∃ ψ : MulChar (Fˣ ⧸ MonoidHom.range (powEnd (F := F) m)) ℂ,
          ψ (Units.mk0 a ha : Fˣ ⧸ _) ≠ 1 :=
        MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity
          (Fˣ ⧸ MonoidHom.range (powEnd (F := F) m)) ℂ
          (fun hh => h (MonoidHom.mem_range.mp (QuotientGroup.eq_one_iff _ |>.mp hh)))
      let ψ := Classical.choose hex
      have hψ := Classical.choose_spec hex
      let φ₁ : MulChar Fˣ ℂ :=
        { toMonoidHom := ψ.comp (mk' (MonoidHom.range (powEnd (F := F) m))),
          map_nonunit' := fun x hx =>
            False.elim (hx ⟨Units.mk x x⁻¹ (by group) (by group), rfl⟩) }
      refine sum_subgroup_eq_zero (K := kummerSubgroup F m) ⟨φ₁, ?_⟩ ?_
      · apply MulChar.ext
        intro x
        rw [MulChar.pow_apply' _ (Nat.pos_iff_ne_zero.mp hm0), ← map_pow]
        show ψ (mk' (MonoidHom.range (powEnd (F := F) m)) (x ^ m)) = (1 : MulChar Fˣ ℂ) x
        have h1 : mk' (MonoidHom.range (powEnd (F := F) m)) (x ^ m) = 1 := by
          rw [← powEnd_apply]
          exact QuotientGroup.eq_one_iff (powEnd (F := F) m x) |>.mpr ⟨x, rfl⟩
        rw [h1, map_one]
        exact (MulChar.one_apply (R := Fˣ) ⟨Units.mk x x⁻¹ (by group) (by group), rfl⟩).symm
      · simpa [φ₁, ψ] using hψ
  rw [hL, hR]
  refine if_congr ⟨fun ⟨b, hb⟩ => ⟨b, Units.ext (by simpa using hb)⟩,
    fun ⟨b, hb⟩ => ⟨b, by simpa using congrArg (fun w : Fˣ => (w : F)) hb⟩⟩ rfl rfl

end Kummer
end FormalDerivativeRiemann
