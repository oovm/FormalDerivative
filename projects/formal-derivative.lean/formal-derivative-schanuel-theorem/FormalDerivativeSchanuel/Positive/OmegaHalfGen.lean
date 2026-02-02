import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication

import FormalDerivativeSchanuel.Positive.OmegaSeriesGen

/-!
# 有理指数 Hahn 扩域片段 `F((u^{1/q}))`（25 号 · 卡点 (i)，一般 `q`）

`k∞ = F((u))` 不完全：对一般 `q = #F`，`u` 无 `q` 次根，故 Frobenius 扭转
`Ω^{(-1)}` 不在 `k∞` 内。把值群从 `ℤ` 扩到 `ℚ`，得

`KQ = HahnSeries ℚ F = F((u^{1/q}))`。

`F = F_q` 完全（`x^q = x`），故「系数取 `q` 次根」是恒等；值群除以 `q` 诱导环同态
`frobInvQ`，即一般 `q` 下的系数逆 Frobenius。本块交付：

* `embedQ : k∞ →+* KQ`（值群 `ℤ ↪ ℚ`）；
* `frobQ`（值群乘 `q`）与 `frobInvQ`（值群除以 `q`），及其系数公式与互逆性；
* `u^{1/q} = single (1/q) 1`。

这是 `q = 2` 版 `OmegaHalf` 的一般化。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace OmegaGen

open HahnSeries

/-- 有理指数 Hahn 扩域片段 `KQ = F((u^{1/q}))`。 -/
abbrev KQ (F : Type*) [Field F] : Type _ := HahnSeries ℚ F

variable (F : Type*) [Field F] [Fintype F]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP F p]

/-- `KQ` 的特征为 `p`。 -/
instance : CharP (KQ F) p :=
  charP_of_injective_ringHom (f := (HahnSeries.C : F →+* KQ F)) HahnSeries.C_injective p

/-- `q = #F ≥ 2`。 -/
theorem two_le_card_G : 2 ≤ Fintype.card F := two_le_card F

/-- `(Fintype.card F : ℚ) ≠ 0`。 -/
theorem cardCastQ_ne_zero : ((Fintype.card F : ℕ) : ℚ) ≠ 0 := by
  have h := two_le_card F
  have : (Fintype.card F : ℚ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card F ≠ 0)
  exact this

/-- `ℤ → ℚ` 的加性单射。 -/
def intToRatHomG : ℤ →+ ℚ where
  toFun n := (n : ℚ)
  map_zero' := by norm_num
  map_add' x y := by push_cast; ring

theorem intToRatHomG_injective : Function.Injective (intToRatHomG) := by
  intro x y h
  simp only [intToRatHomG, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  exact_mod_cast h

theorem intToRatHomG_le_iff (g g' : ℤ) : intToRatHomG g ≤ intToRatHomG g' ↔ g ≤ g' := by
  simp only [intToRatHomG, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast Iff.rfl

/-- 值群除以 `q`（加性）。 -/
def divCardHom : ℚ →+ ℚ where
  toFun x := x / (Fintype.card F : ℚ)
  map_zero' := by simp
  map_add' x y := by ring

/-- 值群乘以 `q`（加性）。 -/
def mulCardHom : ℚ →+ ℚ where
  toFun x := (Fintype.card F : ℚ) * x
  map_zero' := by simp
  map_add' x y := by ring

theorem divCardHom_injective : Function.Injective (divCardHom F) := by
  intro x y h
  simp only [divCardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have hq := cardCastQ_ne_zero F
  field_simp at h
  exact h

theorem divCardHom_le_iff (g g' : ℚ) : divCardHom F g ≤ divCardHom F g' ↔ g ≤ g' := by
  simp only [divCardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℚ) < (Fintype.card F : ℚ))]

theorem mulCardHom_injective : Function.Injective (mulCardHom F) := by
  intro x y h
  simp only [mulCardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  have hq : (0 : ℚ) < (Fintype.card F : ℚ) := by exact_mod_cast (by have := two_le_card F; omega)
  exact mul_left_cancel₀ (ne_of_gt hq) h

theorem mulCardHom_le_iff (g g' : ℚ) : mulCardHom F g ≤ mulCardHom F g' ↔ g ≤ g' := by
  have hq : (0 : ℚ) < (Fintype.card F : ℚ) := by positivity
  simp only [mulCardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- 指数嵌入 `ℤ ↪o ℚ`。 -/
noncomputable def intToRatEmb : ℤ ↪o ℚ :=
  OrderEmbedding.ofMapLEIff intToRatHomG (fun g g' => intToRatHomG_le_iff g g')

/-- 系数层嵌入 `k∞ = F((u)) → KQ = F((u^{1/q}))`。 -/
noncomputable def embedQ : LaurentSeries F →+* KQ F where
  toFun := HahnSeries.embDomain intToRatEmb
  map_one' := HahnSeries.embDomain_one _ (map_zero intToRatHomG)
  map_mul' := HahnSeries.embDomain_mul _ (map_add intToRatHomG)
  map_zero' := HahnSeries.embDomain_zero
  map_add' := HahnSeries.embDomain_add _

theorem embedQ_apply (x : LaurentSeries F) :
    embedQ F x = HahnSeries.embDomain intToRatEmb x := rfl

/-- `embedQ` 在非整点处系数为零。 -/
theorem embedQ_coeff_eq_zero_of_notMem {x : LaurentSeries F} {γ : ℚ}
    (hγ : γ ∉ Set.range (intToRatHomG)) : (embedQ F x).coeff γ = 0 := by
  rw [embedQ_apply]
  exact HahnSeries.embDomain_of_notMem_range hγ

/-- `u^{1/q}`。 -/
noncomputable def uRootQ : KQ F := HahnSeries.single (1 / (Fintype.card F : ℚ)) 1

/-- 正向 Frobenius：值群乘 `q`（系数在 `F_q` 中不动）。 -/
noncomputable def frobQ : KQ F →+* KQ F :=
  HahnSeries.embDomainRingHom (mulCardHom F) (mulCardHom_injective F) (mulCardHom_le_iff F)

/-- 逆 Frobenius：值群除以 `q`（系数在 `F_q` 中不动）。 -/
noncomputable def frobInvQ : KQ F →+* KQ F :=
  HahnSeries.embDomainRingHom (divCardHom F) (divCardHom_injective F) (divCardHom_le_iff F)

/-- `embedQ u = u`（值群从 `ℤ` 到 `ℚ`）。 -/
theorem embedQ_uG : embedQ F (uG F) = HahnSeries.single (1 : ℚ) 1 := by
  rw [uG, embedQ_apply, HahnSeries.embDomain_single]
  congr 1

/-- **`frobQ` 的系数公式**：`(frobQ x).coeff γ = x.coeff (γ/q)`。 -/
theorem frobQ_coeff (x : KQ F) (γ : ℚ) : (frobQ F x).coeff γ = x.coeff (γ / (Fintype.card F : ℚ)) := by
  have h : mulCardHom F (γ / (Fintype.card F : ℚ)) = γ := by
    simp only [mulCardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    field_simp
  conv_lhs => rw [← h]
  exact HahnSeries.embDomain_coeff

/-- **`frobInvQ` 的系数公式**：`(frobInvQ x).coeff γ = x.coeff (q·γ)`。 -/
theorem frobInvQ_coeff (x : KQ F) (γ : ℚ) : (frobInvQ F x).coeff γ = x.coeff ((Fintype.card F : ℚ) * γ) := by
  have h : divCardHom F ((Fintype.card F : ℚ) * γ) = γ := by
    simp only [divCardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    field_simp
  conv_lhs => rw [← h]
  exact HahnSeries.embDomain_coeff

/-- **`embedQ` 的系数公式**：`(embedQ x).coeff (n:ℚ) = x.coeff n`（`n ∈ ℤ`）。 -/
theorem embedQ_coeff (x : LaurentSeries F) (n : ℤ) :
    (embedQ F x).coeff (intToRatHomG n) = x.coeff n :=
  HahnSeries.embDomain_coeff

/-- **正、逆 Frobenius 互逆**：`frobInvQ (frobQ x) = x`。 -/
theorem frobInvQ_frobQ (x : KQ F) : frobInvQ F (frobQ F x) = x := by
  ext γ
  rw [frobInvQ_coeff, frobQ_coeff]
  congr 1
  field_simp

/-- **正、逆 Frobenius 互逆**：`frobQ (frobInvQ x) = x`。 -/
theorem frobQ_frobInvQ (x : KQ F) : frobQ F (frobInvQ F x) = x := by
  ext γ
  rw [frobQ_coeff, frobInvQ_coeff]
  congr 1
  field_simp

/-- `frobQ` 单射。 -/
theorem frobQ_injective : Function.Injective (frobQ F) := by
  intro x y h
  ext δ
  have hcoeff := congrArg (fun z : KQ F => z.coeff (mulCardHom F δ)) h
  rw [frobQ_coeff, frobQ_coeff] at hcoeff
  have harg : mulCardHom F δ / (Fintype.card F : ℚ) = δ := by
    simp only [mulCardHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    field_simp
  rwa [harg] at hcoeff

end OmegaGen
end Positive
end FormalDerivativeSchanuel
