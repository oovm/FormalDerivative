import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card

set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Kummer 纤维计数（逻辑块 G3a）

有限域 `F`、`m ∣ q−1`、`0 < m` 时，方程 `y^m = a` 的解数：

* `a = 0`：`1`（仅 `y = 0`）；
* `a ≠ 0` 且 `a` 是 `Fˣ` 中的 `m` 次幂：`m`（纤维 = 核的平移陪集）；
* 否则：`0`。

这是二次 `etaC` 纤维判据向任意次 Kummer 覆盖 `y^m = D(x)` 的推广，
是 G4 点数分解的纤维半边。证明只用：

1. `Fˣ` 循环（`IsCyclic.exists_generator`）：`m` 次单位根群 = 生成元的
   `(q−1)/m` 次幂生成的 `m` 阶子群（`card_ker_powEnd`）；
2. 陪集双射（纤维 = 核平移）。

不含特征求和；`Σ_{χ^m=1} χ(a)` 与解数的恒等式在 G3b（对偶化路线）接入。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Subgroup

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `Fˣ` 的 `m` 次幂自同态。 -/
def powEnd (m : ℕ) : Fˣ →* Fˣ where
  toFun := fun x => x ^ m
  map_one' := one_pow m
  map_mul' := fun x y => mul_pow x y m

theorem powEnd_apply (m : ℕ) (x : Fˣ) : powEnd m x = x ^ m := rfl

/-- **Kummer 核计数**：`m ∣ #Fˣ`、`0 < m` 时 `{z ∈ Fˣ : z^m = 1}` 有 `m` 个元素。 -/
theorem card_ker_powEnd {m : ℕ} (hm : m ∣ Fintype.card Fˣ) (hm0 : 0 < m) :
    Nat.card {z : Fˣ | z ^ m = 1} = m := by
  classical
  have hle : Nat.card {z : Fˣ | z ^ m = 1} ≤ m := by
    simpa using IsCyclic.card_pow_eq_one_le (α := Fˣ) (n := m) hm0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hn : orderOf g = Fintype.card Fˣ := by
    rw [← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hdiv : Fintype.card Fˣ / m ∣ Fintype.card Fˣ := Nat.div_dvd_of_dvd hm
  have hmul : Fintype.card Fˣ = m * (Fintype.card Fˣ / m) := by
    rw [mul_comm, Nat.div_mul_cancel hm]
  have hζ : orderOf (g ^ (Fintype.card Fˣ / m)) = m := by
    rw [orderOf_pow, hn, Nat.gcd_eq_right hdiv,
      Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hm) hm0) hmul]
  have hgm : (g ^ (Fintype.card Fˣ / m)) ^ (m : ℤ) = 1 := by
    have := pow_orderOf_eq_one (g ^ (Fintype.card Fˣ / m))
    rwa [hζ] at this
  have hsub : (zpowers (g ^ (Fintype.card Fˣ / m)) : Set Fˣ) ⊆ {z : Fˣ | z ^ m = 1} := by
    intro z hz
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    show ((g ^ (Fintype.card Fˣ / m)) ^ k) ^ m = 1
    rw [← zpow_natCast _ m, ← zpow_mul, mul_comm, zpow_mul, hgm, one_zpow]
  have hge : m ≤ Nat.card {z : Fˣ | z ^ m = 1} := by
    have h1 : m = Nat.card (zpowers (g ^ (Fintype.card Fˣ / m))) := by
      rw [Nat.card_zpowers, hζ]
    have h2 : Nat.card (zpowers (g ^ (Fintype.card Fˣ / m))) ≤
        Nat.card {z : Fˣ | z ^ m = 1} :=
      Nat.card_le_card_of_injective (fun z => ⟨z.1, hsub z.2⟩)
        (fun _ _ h => Subtype.eq (Subtype.mk.inj h))
    omega
  exact le_antisymm hle hge

/-- **非零纤维计数**：`a : Fˣ` 时 `{u ∈ Fˣ : u^m = a}` 有 `m` 个元素（`a` 是 `m` 次幂）
或 `0` 个。 -/
theorem card_pow_eq_a {m : ℕ} (hm : m ∣ Fintype.card Fˣ) (hm0 : 0 < m) (a : Fˣ) :
    Nat.card {u : Fˣ | u ^ m = a} = if ∃ b : Fˣ, b ^ m = a then m else 0 := by
  classical
  by_cases h : ∃ b : Fˣ, b ^ m = a
  · rw [if_pos h]
    obtain ⟨y₀, hy₀⟩ := h
    have hc : Nat.card {u : Fˣ | u ^ m = a} = Nat.card {z : Fˣ | z ^ m = 1} := by
      refine Nat.card_congr ⟨fun u => ⟨y₀⁻¹ * u.1, ?_⟩, fun z => ⟨y₀ * z.1, ?_⟩, ?_, ?_⟩
      · show (y₀⁻¹ * u.1) ^ m = 1
        rw [mul_pow, inv_pow, hy₀, u.2]
        group
      · show (y₀ * z.1) ^ m = a
        rw [mul_pow, hy₀, z.2, mul_one]
      · intro u; exact Subtype.ext (by group)
      · intro z; exact Subtype.ext (by group)
    rw [hc, card_ker_powEnd hm hm0]
  · rw [if_neg h]
    have hempty : {u : Fˣ | u ^ m = a} = ∅ :=
      Set.eq_empty_of_forall_notMem fun u hu => h ⟨u, hu⟩
    rw [hempty]
    simp

/-- 单位幂与域幂的取值桥接。 -/
private lemma coe_pow_eq_mk0 {a : F} (ha : a ≠ 0) {m : ℕ} {b : Fˣ} :
    (b : F) ^ m = a ↔ b ^ m = Units.mk0 a ha := by
  constructor
  · intro h
    exact Units.ext (by simpa using h)
  · intro h
    simpa using congrArg (fun w : Fˣ => (w : F)) h

/-- **Kummer 纤维计数**：`m ∣ q−1`、`0 < m` 时
`{y ∈ F : y^m = a}` 的元素数 = `if a = 0 then 1 else if a 是 m 次幂 then m else 0`。 -/
theorem card_kummer_fiber {m : ℕ} (hm : m ∣ Fintype.card F - 1) (hm0 : 0 < m) (a : F) :
    Nat.card {y : F | y ^ m = a} =
      if a = 0 then 1 else if ∃ b : Fˣ, (b : F) ^ m = a then m else 0 := by
  classical
  by_cases ha : a = 0
  · rw [if_pos ha]
    subst ha
    have hset : {y : F | y ^ m = 0} = {0} := by
      ext y
      rw [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => (pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hm0)).mp h,
        fun h => by rw [h]; exact zero_pow (Nat.pos_iff_ne_zero.mp hm0)⟩
    rw [hset]
    simp
  · rw [if_neg ha]
    have hcong : Nat.card {y : F | y ^ m = a} = Nat.card {u : Fˣ | (u : F) ^ m = a} := by
      refine Nat.card_congr ⟨fun y => ⟨Units.mk0 y.1 ?_, y.2⟩, fun u => ⟨u.1, u.2⟩, ?_, ?_⟩
      · intro h
        apply ha
        rw [← y.2, h, zero_pow (Nat.pos_iff_ne_zero.mp hm0)]
      · intro y; exact Subtype.ext rfl
      · intro u; exact Subtype.ext (Units.ext rfl)
    rw [hcong]
    have hkey : Nat.card {u : Fˣ | (u : F) ^ m = a} =
        Nat.card {v : Fˣ | v ^ m = (Units.mk0 a ha : Fˣ)} := by
      refine Nat.card_congr ⟨fun u => ⟨u.1, (coe_pow_eq_mk0 ha).mp u.2⟩,
        fun v => ⟨v.1, (coe_pow_eq_mk0 ha).mpr v.2⟩,
        fun _ => Subtype.ext rfl, fun _ => Subtype.ext rfl⟩
    rw [hkey, card_pow_eq_a (by rwa [Fintype.card_units]) hm0]
    refine if_congr ⟨fun ⟨b, hb⟩ => ⟨b, (coe_pow_eq_mk0 ha).mpr hb⟩,
      fun ⟨b, hb⟩ => ⟨b, (coe_pow_eq_mk0 ha).mp hb⟩⟩ rfl rfl

/-- **实算锚点**：`F₇` 上 `y³ = 1` 恰有 `3` 个解。 -/
example : (Finset.univ.filter (fun y : ZMod 7 => y ^ 3 = 1)).card = 3 := by decide

end Kummer
end FormalDerivativeRiemann
