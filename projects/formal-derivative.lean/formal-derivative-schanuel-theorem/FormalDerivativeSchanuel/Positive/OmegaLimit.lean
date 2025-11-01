import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.Valued.WithVal

import FormalDerivativeSchanuel.Positive.OmegaValuation

/-!
# ω_N 的极限 Ω(θ)（25 号 · 第 2 步·极限层，q = 2）

差异公式与估值：

`ω_{N+1} − ω_N = −ω_N·θ·u^{2^{N+1}}`，故
`v(ω_{N+1} − ω_N) = v(ω_N) + v(θ) + v(u^{2^{N+1}})
                 = exp(0 + 1 − 2^{N+1}) = exp(−(2^{N+1} − 1)) → 0`。

于是 ω_N 是 Cauchy 序列；`k∞` 完备，极限 `L := lim ω_N` 存在，且由 `v` 连续与
`v(ω_N) = 1` 得 `v(L) = 1 ≠ 0`，即 **`L ≠ 0`**。

这就是 blueprint 第 3 步要固定的点值 `Ω(θ)`（差一个 `θ²` 归一化常数，另列）。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace Omega

open Filter
open scoped Topology WithZeroTopology

/-- 差异公式：`ω_{N+1} − ω_N = −ω_N·θ·u^{2^{N+1}}`。 -/
theorem omegaPart_succ_sub (N : ℕ) :
    omegaPart (N + 1) - omegaPart N = -(omegaPart N * thetaInf * uInf ^ (2 ^ (N + 1))) := by
  rw [omegaPart, Finset.prod_range_succ, ← omegaPart]
  ring

/-- `exp` 的乘法律：`exp a * exp b = exp (a + b)`。 -/
theorem withZero_exp_mul (a b : ℤ) :
    WithZero.exp a * WithZero.exp b = WithZero.exp (a + b) := by
  rw [WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd,
    ← WithZero.coe_mul, ofAdd_add]

/-- 差异的赋值：`v(ω_{N+1} − ω_N) = exp(−(2^{N+1}−1))`。 -/
theorem v_omegaPart_succ_sub (N : ℕ) :
    Valued.v (omegaPart (N + 1) - omegaPart N) = WithZero.exp (-(2 ^ (N + 1) - 1 : ℤ)) := by
  rw [omegaPart_succ_sub, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    v_omegaPart, v_thetaInf, v_uInf_pow']
  rw [one_mul, withZero_exp_mul]
  congr 1
  push_cast
  ring

/-- 估值判据：若 `v ∘ f → 0`，则 `f → 0`（任意值域为 `ℤᵐ⁰` 的赋值域）。 -/
theorem tendsto_zero_of_valuation_tendsto {L : Type*} [Field L]
    [Valued L (WithZero (Multiplicative ℤ))] {f : ℕ → L}
    (h : Tendsto (fun N => Valued.v (f N)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero L (WithZero (Multiplicative ℤ))).tendsto_right_iff]
  rintro γ -
  have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ (0 : WithZero (Multiplicative ℤ)) := by
    intro h
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simpa using h))
  obtain ⟨k, hk⟩ : ∃ k : ℤ,
      WithZero.exp k = MonoidWithZeroHom.ValueGroup₀.embedding γ.1 :=
    ⟨WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1), WithZero.exp_log hne⟩
  have h' := (WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff.mp h
  filter_upwards [h' (WithZero.exp k) (fun h => WithZero.exp_ne_zero h)] with N hN
  exact (Valuation.restrict_lt_iff_lt_embedding
    (v := (Valued.v : Valuation L (WithZero (Multiplicative ℤ))))
    (x := f N) (g := γ.1)).mpr (by rw [← hk]; exact hN)

/-- 估值判据（任意值群）：若 `v ∘ f → 0`，则 `f → 0`。 -/
theorem tendsto_zero_of_valuation_tendsto' {L Γ₀ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued L Γ₀] {f : ℕ → L}
    (h : Tendsto (fun N => Valued.v (f N)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero L Γ₀).tendsto_right_iff]
  rintro γ -
  have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ (0 : Γ₀) := by
    intro h0
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simpa using h0))
  have h' := (WithZeroTopology.hasBasis_nhds_zero (Γ₀ := Γ₀)).tendsto_right_iff.mp h
  filter_upwards [h' (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) hne] with N hN
  exact (Valuation.restrict_lt_iff_lt_embedding
    (v := (Valued.v : Valuation L Γ₀)) (x := f N) (g := γ.1)).mpr hN

/-- 差异序列趋于零。 -/
theorem tendsto_omegaPart_succ_sub :
    Tendsto (fun N => omegaPart (N + 1) - omegaPart N) atTop (𝓝 0) := by
  apply tendsto_zero_of_valuation_tendsto
  have hv : (fun N => Valued.v (omegaPart (N + 1) - omegaPart N))
      = fun N => WithZero.exp (-(2 ^ (N + 1) - 1 : ℤ)) := by
    funext N; exact v_omegaPart_succ_sub N
  rw [hv]
  rw [(WithZeroTopology.hasBasis_nhds_zero
    (Γ₀ := WithZero (Multiplicative ℤ))).tendsto_right_iff]
  intro g hg
  obtain ⟨k, hk⟩ : ∃ k : ℤ, g = WithZero.exp k :=
    ⟨WithZero.log g, (WithZero.exp_log hg).symm⟩
  refine Filter.eventually_atTop.mpr ⟨(1 - k).toNat, fun N hN => ?_⟩
  rw [hk, Set.mem_Iio, WithZero.exp_lt_exp]
  by_cases hle : (1 - k : ℤ) ≤ 0
  · have : (0 : ℤ) < (2 : ℤ) ^ (N + 1) := by positivity
    omega
  · have hpos : 0 < (1 - k : ℤ) := lt_of_not_ge hle
    have hM : ((1 - k).toNat : ℤ) = (1 - k) := by
      rw [Int.toNat_of_nonneg (le_of_lt hpos)]
    have hN' : ((1 - k).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
    have hp : (N : ℤ) + 1 < (2 : ℤ) ^ (N + 1) := by
      have h := Nat.lt_two_pow_self (n := N + 1)
      have h' : ((N + 1 : ℕ) : ℤ) < ((2 ^ (N + 1) : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      exact h'
    omega

/-! ## 极限 Ω(θ) -/

/-- 跳跃趋于零 ⇒ Cauchy（非阿基米德望远镜求和，任意值域为 `ℤᵐ⁰` 的赋值域）。 -/
theorem cauchySeq_of_tendsto_sub {L : Type*} [Field L]
    [Valued L (WithZero (Multiplicative ℤ))] {u : ℕ → L}
    (h : Tendsto (fun n => u (n + 1) - u n) atTop (𝓝 0)) : CauchySeq u := by
  rw [cauchySeq_iff]
  intro V hV
  rw [(Valued.hasBasis_uniformity L (WithZero (Multiplicative ℤ))).mem_iff] at hV
  obtain ⟨γ, -, hγV⟩ := hV
  have hne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ (0 : WithZero (Multiplicative ℤ)) := by
    intro h0
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simpa using h0))
  obtain ⟨m, hm⟩ : ∃ m : ℤ,
      WithZero.exp m = MonoidWithZeroHom.ValueGroup₀.embedding γ.1 :=
    ⟨WithZero.log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1), WithZero.exp_log hne⟩
  have hvstep : Tendsto (fun n => Valued.v.restrict (u (n + 1) - u n)) atTop (𝓝 0) := by
    have hc := (Valued.continuous_valuation.tendsto (0 : L)).comp h
    simpa [Function.comp_def] using hc
  have hstep : ∀ᶠ n in atTop,
      Valued.v (u (n + 1) - u n) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    have hb : (𝓝 (0 : (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).ValueGroup₀)).HasBasis
        (fun x : (Valued.v : Valuation L (WithZero (Multiplicative ℤ))).ValueGroup₀ => x ≠ 0)
        (fun x => Set.Iio x) := WithZeroTopology.hasBasis_nhds_zero
    have h' := hb.tendsto_right_iff.mp hvstep
    filter_upwards [h' γ.1 γ.ne_zero] with n hn
    exact (Valuation.restrict_lt_iff_lt_embedding (x := u (n + 1) - u n) (g := γ.1)).mp hn
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hstep
  refine ⟨N₀, fun k hk l hl => hγV ?_⟩
  show Valued.v.restrict (u l - u k) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding (x := u l - u k) (g := γ.1)]
  have hzero : Valued.v (0 : L) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    rw [map_zero]
    exact zero_lt_iff.mpr hne
  have htel : ∀ d k : ℕ, N₀ ≤ k →
      Valued.v (u (k + d) - u k) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
    intro d
    induction d with
    | zero =>
        intro k _
        rw [Nat.add_zero, sub_self]
        exact hzero
    | succ d ih =>
        intro k hk
        have hsplit : u (k + (d + 1)) - u k
            = (u (k + d) - u k) + (u (k + d + 1) - u (k + d)) := by
          rw [show k + (d + 1) = k + d + 1 by omega]
          ring
        rw [hsplit]
        exact lt_of_le_of_lt (Valuation.map_add Valued.v _ _)
          (max_lt (ih k hk) (hN₀ (k + d) (by omega)))
  rcases le_total k l with hkl | hlk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
    exact htel d k hk
  · rw [Valuation.map_sub_swap]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlk
    exact htel d l hl

/-- `ω_N` 是 Cauchy 序列。 -/
theorem cauchySeq_omegaPart : CauchySeq omegaPart :=
  cauchySeq_of_tendsto_sub tendsto_omegaPart_succ_sub

/-- 极限点 `Ω(θ) := lim_N ω_N ∈ k∞`（`k∞` 完备）。 -/
noncomputable def omegaAtTheta : KInf :=
  Classical.choose (cauchySeq_tendsto_of_complete cauchySeq_omegaPart)

/-- `ω_N → Ω(θ)`。 -/
theorem tendsto_omegaPart : Tendsto omegaPart atTop (𝓝 omegaAtTheta) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete cauchySeq_omegaPart)

/-- 极限的赋值：`v(Ω(θ)) = 1`。 -/
theorem v_omegaAtTheta : Valued.v omegaAtTheta = 1 := by
  have hv : Tendsto (fun N => Valued.v.restrict (omegaPart N)) atTop
      (𝓝 (Valued.v.restrict omegaAtTheta)) :=
    (Valued.continuous_valuation.tendsto omegaAtTheta).comp tendsto_omegaPart
  have h1 : Tendsto (fun N => Valued.v.restrict (omegaPart N)) atTop (𝓝 1) := by
    have heq : (fun N => Valued.v.restrict (omegaPart N)) = fun _ => (1 : _) := by
      funext N
      rw [Valuation.restrict_eq_one_iff]
      exact v_omegaPart N
    rw [heq]
    exact tendsto_const_nhds
  have hres : Valued.v.restrict omegaAtTheta = 1 := tendsto_nhds_unique hv h1
  have h := congrArg MonoidWithZeroHom.ValueGroup₀.embedding hres
  simpa using h

/-- **`Ω(θ) ≠ 0`**：极限的赋值为 `1` 而非 `0`。 -/
theorem omegaAtTheta_ne_zero : omegaAtTheta ≠ 0 := by
  intro h
  have hv := v_omegaAtTheta
  rw [h, map_zero] at hv
  exact zero_ne_one hv

end Omega
end Positive
end FormalDerivativeSchanuel
