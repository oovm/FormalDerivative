import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.HahnSeries.Multiplication

import FormalDerivativeSchanuel.Positive.OmegaSquare

/-!
# 半整数 Hahn 扩域 `C∞` 片段（25 号 · 卡点 (i)，q = 2）

`k∞ = F₂((u))` 非完全：`u` 无平方根，故 Frobenius 扭转 `Ω^{(-1)}` 不在 `k∞` 内。
把值群从 `ℤ` 扩到 `ℚ`，得

`H = HahnSeries ℚ F₂ = F₂((u^{1/2}))`（半整数指数 Laurent 级数）。

`F₂` 完全，故“系数取平方根”是恒等；值群折半 `γ ↦ γ/2` 诱导环同态
`frobInv : H →+* H`，即 `q = 2` 下的系数逆 Frobenius。本块交付：

* `embedHalf : k∞ →+* H`（值群 `ℤ ↪ ℚ`）；
* `uHalf = u^{1/2}`、`frobInv`；
* 基本系数公式：`frobInv x` 的第 `γ` 个系数是 `x` 的第 `2γ` 个系数。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open HahnSeries

/-- 半整数 Hahn 扩域片段 `H = F₂((u^{1/2}))`。 -/
abbrev KHalf : Type := HahnSeries ℚ (ZMod 2)

/-- `H` 的特征为 `2`。 -/
instance : CharP KHalf 2 :=
  charP_of_injective_ringHom (f := (HahnSeries.C : ZMod 2 →+* KHalf))
    HahnSeries.C_injective 2

/-- 值群折半 `γ ↦ γ/2`（加性）。 -/
def halfHom : ℚ →+ ℚ where
  toFun x := x / 2
  map_zero' := by norm_num
  map_add' x y := by ring

/-- 值群加倍 `γ ↦ 2γ`（加性）。 -/
def doubleHom : ℚ →+ ℚ where
  toFun x := 2 * x
  map_zero' := by norm_num
  map_add' x y := by ring

/-- `ℤ → ℚ` 的加性同态。 -/
def intToRatHom : ℤ →+ ℚ where
  toFun n := (n : ℚ)
  map_zero' := by norm_num
  map_add' x y := by push_cast; ring

theorem halfHom_injective : Function.Injective halfHom := by
  intro x y h
  simp only [halfHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  linarith

theorem halfHom_le_iff (g g' : ℚ) : halfHom g ≤ halfHom g' ↔ g ≤ g' := by
  simp only [halfHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor <;> intro h <;> linarith

theorem doubleHom_injective : Function.Injective doubleHom := by
  intro x y h
  simp only [doubleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  linarith

theorem doubleHom_le_iff (g g' : ℚ) : doubleHom g ≤ doubleHom g' ↔ g ≤ g' := by
  simp only [doubleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  constructor <;> intro h <;> linarith

theorem intToRatHom_injective : Function.Injective intToRatHom := by
  intro x y h
  simp only [intToRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  exact_mod_cast h

theorem intToRatHom_le_iff (g g' : ℤ) : intToRatHom g ≤ intToRatHom g' ↔ g ≤ g' := by
  simp only [intToRatHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  exact_mod_cast Iff.rfl

/-- 系数层嵌入 `k∞ = F₂((u)) → H = F₂((u^{1/2}))`。 -/
noncomputable def embedHalf : KInf →+* KHalf :=
  HahnSeries.embDomainRingHom intToRatHom intToRatHom_injective intToRatHom_le_iff

/-- `u^{1/2}`。 -/
noncomputable def uHalf : KHalf := HahnSeries.single (1 / 2 : ℚ) 1

/-- 系数逆 Frobenius：值群折半、系数不动。 -/
noncomputable def frobInv : KHalf →+* KHalf :=
  HahnSeries.embDomainRingHom halfHom halfHom_injective halfHom_le_iff

/-- `embedHalf u = u`（值群从 `ℤ` 到 `ℚ`）。 -/
theorem embedHalf_uInf : embedHalf uInf = HahnSeries.single (1 : ℚ) 1 := by
  rw [uInf]
  simp [embedHalf, HahnSeries.embDomainRingHom, HahnSeries.embDomain_single, intToRatHom]

/-- `uHalf² = u`（在 `H` 中）。 -/
theorem uHalf_sq : uHalf ^ 2 = embedHalf uInf := by
  rw [embedHalf_uInf, uHalf, pow_two, HahnSeries.single_mul_single]
  norm_num

/-- `frobInv uHalf = u^{1/4}`。 -/
theorem frobInv_uHalf : frobInv uHalf = HahnSeries.single (1 / 4 : ℚ) 1 := by
  rw [uHalf]
  simp [frobInv, halfHom, HahnSeries.embDomainRingHom, HahnSeries.embDomain_single]
  congr 1
  norm_num

/-- **逆 Frobenius 作用在 `u` 上**：`frobInv u = u^{1/2}`。 -/
theorem frobInv_uInf : frobInv (embedHalf uInf) = uHalf := by
  rw [embedHalf_uInf, uHalf]
  simp [frobInv, halfHom, HahnSeries.embDomainRingHom, HahnSeries.embDomain_single]

/-- **逆 Frobenius 的系数公式**：`(frobInv x).coeff γ = x.coeff (2γ)`（值群可除）。 -/
theorem frobInv_coeff (x : KHalf) (γ : ℚ) :
    (frobInv x).coeff γ = x.coeff (2 * γ) := by
  have h : halfHom (2 * γ) = γ := by
    simp only [halfHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  conv_lhs => rw [← h]
  exact HahnSeries.embDomain_coeff

/-- **`embedHalf` 的系数公式**：`(embedHalf x).coeff γ = x.coeff γ`（`γ ∈ ℤ`）。 -/
theorem embedHalf_coeff (x : KInf) (n : ℤ) :
    (embedHalf x).coeff (intToRatHom n) = x.coeff n :=
  HahnSeries.embDomain_coeff

/-! ## 平方恒等式 `(frobInv x)² = x` -/

/-- 正 Frobenius：值群加倍（系数在 `F₂` 中不变）。 -/
noncomputable def frob : KHalf →+* KHalf :=
  HahnSeries.embDomainRingHom doubleHom doubleHom_injective doubleHom_le_iff

/-- **正 Frobenius 的系数公式**：`(frob x).coeff γ = x.coeff (γ/2)`。 -/
theorem frob_coeff (x : KHalf) (γ : ℚ) : (frob x).coeff γ = x.coeff (γ / 2) := by
  have h : doubleHom (γ / 2) = γ := by
    simp only [doubleHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    ring
  conv_lhs => rw [← h]
  exact HahnSeries.embDomain_coeff

/-- **交换配对引理**：swap-闭且无不动点的有限对的对称函数之和为 `0`（特征 2）。 -/
theorem sum_swap_eq_zero {R : Type*} [CommRing R] [CharP R 2]
    {s : Finset (ℚ × ℚ)} {f : ℚ → ℚ → R}
    (hswap : ∀ p ∈ s, (p.2, p.1) ∈ s)
    (hfix : ∀ p ∈ s, p.1 = p.2 → False)
    (hsym : ∀ a b, f a b = f b a) :
    ∑ p ∈ s, f p.1 p.2 = 0 := by
  classical
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    show f p.1 p.2 + f p.2 p.1 = 0
    rw [hsym p.2 p.1]
    exact CharTwo.add_eq_zero.mpr rfl
  · intro p hp _ h
    exact hfix p hp (by simpa using (congrArg Prod.fst h).symm)
  · intro p hp
    exact hswap p hp
  · intro p hp
    rfl

/-- `ZMod 2` 中 `a² = a`。 -/
theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  revert a
  decide

/-- **正 Frobenius 等于平方**：`x² = frob x`（交换配对，特征 2）。 -/
theorem mul_self_eq_frob (x : KHalf) : x * x = frob x := by
  classical
  ext γ
  rw [HahnSeries.coeff_mul, frob_coeff]
  set s := Finset.antidiagonal x.isPWO_support x.isPWO_support γ with hs_def
  set c : ℚ × ℚ := (γ / 2, γ / 2) with hc_def
  have hmem : ∀ p ∈ s, p.1 ∈ x.support ∧ p.2 ∈ x.support ∧ p.1 + p.2 = γ := by
    intro p hp
    exact (Finset.mem_antidiagonal).mp hp
  have hswap : ∀ p ∈ s, (p.2, p.1) ∈ s := by
    intro p hp
    obtain ⟨h1, h2, hsum⟩ := hmem p hp
    exact (Finset.mem_antidiagonal).mpr ⟨h2, h1, by rw [← hsum]; ring⟩
  by_cases hc : c ∈ s
  · have hzero : ∑ p ∈ s.erase c, x.coeff p.1 * x.coeff p.2 = 0 := by
      refine sum_swap_eq_zero (f := fun a b => x.coeff a * x.coeff b) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_erase] at hp ⊢
        refine ⟨?_, hswap p hp.2⟩
        intro h
        exact hp.1 (by simpa [hc_def] using (congrArg Prod.swap h))
      · intro p hp heq
        rw [Finset.mem_erase] at hp
        apply hp.1
        obtain ⟨-, -, hsum⟩ := hmem p hp.2
        have h1 : p.1 = γ / 2 := by
          rw [heq] at hsum
          linarith
        exact Prod.ext h1 (heq.symm.trans h1)
      · intro a b
        ring
    rw [← Finset.sum_erase_add _ _ hc, hzero, zero_add]
    show x.coeff (γ / 2) * x.coeff (γ / 2) = x.coeff (γ / 2)
    exact zmod2_mul_self _
  · have hzero : ∑ p ∈ s, x.coeff p.1 * x.coeff p.2 = 0 := by
      refine sum_swap_eq_zero (f := fun a b => x.coeff a * x.coeff b) hswap ?_ ?_
      · intro p hp heq
        obtain ⟨-, -, hsum⟩ := hmem p hp
        apply hc
        rw [hc_def]
        refine (Finset.mem_antidiagonal).mpr ⟨?_, ?_, ?_⟩
        · rw [heq] at hsum
          have h1 : p.1 = γ / 2 := by linarith
          show γ / 2 ∈ x.support
          rw [← h1]
          exact (hmem p hp).1
        · rw [heq] at hsum
          have h1 : p.1 = γ / 2 := by linarith
          show γ / 2 ∈ x.support
          rw [← h1, heq]
          exact (hmem p hp).2.1
        · rw [heq] at hsum
          linarith
      · intro a b
        ring
    have hx0 : x.coeff (γ / 2) = 0 := by
      by_contra hne
      apply hc
      rw [hc_def]
      exact (Finset.mem_antidiagonal).mpr
        ⟨(HahnSeries.mem_support _ _).mpr hne, (HahnSeries.mem_support _ _).mpr hne, by ring⟩
    rw [hzero, hx0]

/-- 正、逆 Frobenius 互逆：`frobInv (frob x) = x`。 -/
theorem frobInv_frob (x : KHalf) : frobInv (frob x) = x := by
  ext γ
  rw [frobInv_coeff, frob_coeff]
  congr 1
  ring

/-- 正、逆 Frobenius 互逆：`frob (frobInv x) = x`。 -/
theorem frob_frobInv (x : KHalf) : frob (frobInv x) = x := by
  ext γ
  rw [frob_coeff, frobInv_coeff]
  congr 1
  ring

/-- **核心平方恒等式**：`(frobInv x)² = x`。 -/
theorem frobInv_sq (x : KHalf) : frobInv x ^ 2 = x := by
  rw [pow_two, ← map_mul, mul_self_eq_frob, frobInv_frob]

/-! ## `Ω` 的 Frobenius 扭转 -/

/-- **系数级扭转**：`frobInv(a_{k+1}) = a_{k+1} − u·a_k`（`u` 为 `k∞` 中的 `1/θ` 的像）。 -/
theorem frobInv_embedHalf_omegaCoeff (k : ℕ) :
    frobInv (embedHalf (omegaCoeff (k + 1)))
      = embedHalf (omegaCoeff (k + 1)) - embedHalf uInf * embedHalf (omegaCoeff k) := by
  have hsquare : (embedHalf (omegaCoeff (k + 1))
        - embedHalf uInf * embedHalf (omegaCoeff k)) ^ 2
      = embedHalf (omegaCoeff (k + 1)) := by
    rw [CharTwo.sub_eq_add, CharTwo.add_sq, mul_pow]
    rw [← map_pow, ← map_pow, ← map_pow]
    rw [← map_mul, ← map_add]
    have harg : omegaCoeff (k + 1) ^ 2 + uInf ^ 2 * omegaCoeff k ^ 2
        = omegaCoeff (k + 1) := by
      rw [← CharTwo.sub_eq_add]
      exact omegaCoeff_twist_coeff k
    rw [harg]
  have h1 : frobInv (embedHalf (omegaCoeff (k + 1)))
        * frobInv (embedHalf (omegaCoeff (k + 1))) = embedHalf (omegaCoeff (k + 1)) := by
    rw [← pow_two]
    exact frobInv_sq _
  have h2 : (embedHalf (omegaCoeff (k + 1))
        - embedHalf uInf * embedHalf (omegaCoeff k))
        * (embedHalf (omegaCoeff (k + 1))
          - embedHalf uInf * embedHalf (omegaCoeff k)) = embedHalf (omegaCoeff (k + 1)) := by
    rw [← pow_two]
    exact hsquare
  exact CharTwo.mul_self_inj.mp (h1.trans h2.symm)

/-- **级数级 Frobenius 扭转**：
`Ω^{(-1)}(t) = (1 − t·u)·Ω(t)`，其中 `Ω^{(-1)}` 是系数逐项逆 Frobenius。 -/
theorem omegaSeries_twist :
    PowerSeries.map frobInv (PowerSeries.map embedHalf omegaSeries)
      = (1 - PowerSeries.C (embedHalf uInf) * PowerSeries.X)
        * PowerSeries.map embedHalf omegaSeries := by
  apply PowerSeries.ext
  intro k
  rcases k with _ | k
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_zero_omegaSeries, map_one, map_one]
    have hcoeff : PowerSeries.coeff 0
        ((1 - PowerSeries.C (embedHalf uInf) * PowerSeries.X)
          * PowerSeries.map embedHalf omegaSeries) = 1 := by
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.X_mul, PowerSeries.coeff_zero_mul_X, mul_zero, sub_zero]
      rw [PowerSeries.coeff_map, coeff_zero_omegaSeries, map_one]
    rw [hcoeff]
  · rw [PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_omegaSeries]
    have hcoeff : PowerSeries.coeff (k + 1)
        ((1 - PowerSeries.C (embedHalf uInf) * PowerSeries.X)
          * PowerSeries.map embedHalf omegaSeries)
        = embedHalf (omegaCoeff (k + 1)) - embedHalf uInf * embedHalf (omegaCoeff k) := by
      rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul,
        PowerSeries.X_mul, PowerSeries.coeff_succ_mul_X]
      rw [PowerSeries.coeff_map, coeff_omegaSeries, PowerSeries.coeff_map, coeff_omegaSeries]
    rw [hcoeff]
    exact frobInv_embedHalf_omegaCoeff k

end Omega
end Positive
end FormalDerivativeSchanuel
