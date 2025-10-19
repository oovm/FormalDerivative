import FormalDerivativeRiemann.KummerFermat
import FormalDerivativeRiemann.DiagonalWeilBound

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Fermat 曲线的 Weil 界（逻辑块 F3-c）

`χ` 为 `m` 阶、`ψ` 为 `d` 阶特征，`gcd(m,d) = 1`，`c ≠ 0`。由 F3-b 的展开逐项取模长：

* 权重 `ψ^j(c)·χ(c)·χ(−1)` 的三个因子都在单位圆上（`‖χ a‖ = 1`，`a ≠ 0`）；
* 每个 `J(χ, ψ^j)` 的模长为 `√q`（`χ, ψ^j, χψ^j` 均非平凡，后者由
  `gcd(m,d) = 1` 保证）；
* 共 `d − 1` 项。

于是 `‖Σ_x χ(x^d − c)‖ ≤ (d−1)√q`，且 Fermat 曲线 `y^m = x^d − c` 满足

`‖N_aff − q‖ ≤ (m−1)(d−1)√q = 2g√q`（`g = (m−1)(d−1)/2`）。
-/

namespace FormalDerivativeRiemann
namespace PowerFiber

open Finset MulChar
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 非零元素在乘性特征下的取值非零。 -/
theorem apply_ne_zero {χ : MulChar F ℂ} {a : F} (ha : a ≠ 0) : χ a ≠ 0 := by
  intro h0
  have h1 : χ (a * a⁻¹) = χ a * χ a⁻¹ := map_mul χ a a⁻¹
  rw [mul_inv_cancel₀ ha, h0, zero_mul] at h1
  have h2 : χ (1 : F) = 1 := map_one χ
  rw [h2] at h1
  exact one_ne_zero h1

/-- 非零元素在乘性特征下的取值模长为 `1`。 -/
theorem norm_apply_eq_one {χ : MulChar F ℂ} {a : F} (ha : a ≠ 0) : ‖χ a‖ = 1 := by
  classical
  have h1 : (χ a) ^ orderOf χ = 1 := by
    have hpow : χ ^ orderOf χ = 1 := pow_orderOf_eq_one χ
    have h2 := DFunLike.congr_fun hpow a
    rwa [MulChar.pow_apply' _ (orderOf_pos χ).ne' a,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)] at h2
  have h2 : ‖χ a‖ ^ orderOf χ = 1 := by
    rw [← norm_pow, h1, norm_one]
  have hpos : orderOf χ ≠ 0 := (orderOf_pos χ).ne'
  have hnn : 0 ≤ ‖χ a‖ := norm_nonneg _
  rcases lt_trichotomy ‖χ a‖ 1 with h | h | h
  · exact absurd h2 (ne_of_lt (by simpa using pow_lt_pow_left₀ h hnn hpos))
  · exact h
  · exact absurd h2 (ne_of_gt (by simpa using pow_lt_pow_left₀ h (by norm_num) hpos))

/-- **Fermat 型特征和的平方根界**：`‖Σ_x χ(x^d − c)‖ ≤ (d−1)√q`。 -/
theorem norm_sum_pow_sub_le {χ ψ : MulChar F ℂ} {m d : ℕ}
    (hχ : orderOf χ = m) (hχne : χ ≠ 1) (hψ : orderOf ψ = d)
    (hcop : Nat.Coprime m d) {c : F} (hc : c ≠ 0) :
    ‖∑ x : F, χ (x ^ d - c)‖ ≤ ((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  have hd0 : 0 < d := hψ ▸ orderOf_pos ψ
  obtain ⟨θ, hθ⟩ := Diagonal.exists_addChar_ne_one (F := F)
  rw [sum_pow_sub_jacobi hχne hψ hc]
  calc ‖∑ j ∈ Finset.Icc 1 (d - 1),
        ((ψ ^ j) c * χ c * χ (-1)) * jacobiSum χ (ψ ^ j)‖
      ≤ ∑ j ∈ Finset.Icc 1 (d - 1),
          ‖((ψ ^ j) c * χ c * χ (-1)) * jacobiSum χ (ψ ^ j)‖ := norm_sum_le _ _
    _ = ∑ _j ∈ Finset.Icc 1 (d - 1), Real.sqrt (Fintype.card F) := by
        refine Finset.sum_congr rfl (fun j hj => ?_)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjd : j < d := by
          have := (Finset.mem_Icc.mp hj).2
          omega
        have hψj : (ψ ^ j) ≠ 1 := by
          intro h
          have hdvd : orderOf ψ ∣ j := orderOf_dvd_iff_pow_eq_one.mpr h
          rw [hψ] at hdvd
          have hle : d ≤ j := Nat.le_of_dvd (by omega) hdvd
          omega
        have hχψ : χ * (ψ ^ j) ≠ 1 := by
          intro h
          have hψd : (ψ ^ j) ^ d = 1 := by
            rw [← pow_mul, Nat.mul_comm j d, pow_mul, ← hψ, pow_orderOf_eq_one, one_pow]
          have hχd : χ ^ d = 1 := by
            have h1 : (χ * (ψ ^ j)) ^ d = 1 := by rw [h]; exact one_pow d
            rwa [mul_pow, hψd, mul_one] at h1
          have hmd : m ∣ d := by
            rw [← hχ]
            exact orderOf_dvd_iff_pow_eq_one.mpr hχd
          have hg : Nat.gcd m d = 1 := hcop
          have hmdvd1 : m ∣ Nat.gcd m d := Nat.dvd_gcd dvd_rfl hmd
          rw [hg] at hmdvd1
          have hm1 : m = 1 := Nat.dvd_one.mp hmdvd1
          have hord1 : orderOf χ = 1 := by rw [hχ]; exact hm1
          exact hχne (orderOf_eq_one_iff.mp hord1)
        have hJ := norm_jacobiSum χ (ψ ^ j) hχne hψj hχψ θ hθ
        rw [norm_mul, norm_mul, norm_mul, hJ, norm_apply_eq_one (χ := ψ ^ j) hc,
          norm_apply_eq_one (χ := χ) hc,
          norm_apply_eq_one (χ := χ) (a := (-1 : F)) (by norm_num)]
        ring
    _ = ((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
        rw [Finset.sum_const, nsmul_eq_mul,
          show (Finset.Icc 1 (d - 1)).card = d - 1 from by
            rw [Icc_one_pred_eq_erase_range d hd0,
              Finset.card_erase_of_mem (Finset.mem_range.mpr hd0), Finset.card_range]]

/-- **Fermat 曲线的仿射 Weil 界**：`‖N_aff − q‖ ≤ (m−1)(d−1)√q`。 -/
theorem fermat_affine_bound {χ ψ : MulChar F ℂ} {m d : ℕ}
    (hχ : orderOf χ = m) (hψ : orderOf ψ = d) (hm2 : 2 ≤ m)
    (hcop : Nat.Coprime m d) {c : F} (hc : c ≠ 0) :
    ‖(∑ x : F, (Nat.card {y : F | y ^ m = x ^ d - c} : ℂ)) - (Fintype.card F : ℂ)‖
      ≤ ((m - 1) * (d - 1) : ℕ) * Real.sqrt (Fintype.card F) := by
  classical
  have hm0 : 0 < m := by omega
  have hχne : χ ≠ 1 := by
    intro h
    have h1 : orderOf χ = 1 := by rw [h]; exact orderOf_one
    rw [hχ] at h1
    omega
  have hpoint : ∀ x : F, (Nat.card {y : F | y ^ m = x ^ d - c} : ℂ)
      = ∑ i ∈ Finset.range m, (χ (x ^ d - c)) ^ i := fun x => fiber_pow_char hχ (x ^ d - c)
  have hN : (∑ x : F, (Nat.card {y : F | y ^ m = x ^ d - c} : ℂ))
      = ∑ i ∈ Finset.range m, ∑ x : F, (χ (x ^ d - c)) ^ i := by
    rw [Finset.sum_congr rfl (fun x _ => hpoint x), Finset.sum_comm]
  have h0 : (∑ x : F, (χ (x ^ d - c)) ^ 0) = (Fintype.card F : ℂ) := by
    rw [Finset.sum_congr rfl (fun x _ => by rw [pow_zero])]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsplit : (∑ i ∈ Finset.range m, ∑ x : F, (χ (x ^ d - c)) ^ i)
      = (Fintype.card F : ℂ)
        + ∑ i ∈ Finset.Icc 1 (m - 1), ∑ x : F, (χ (x ^ d - c)) ^ i := by
    have hIcc := Icc_one_pred_eq_erase_range m hm0
    have hse := Finset.sum_erase_add (Finset.range m)
      (fun i => ∑ x : F, (χ (x ^ d - c)) ^ i) (Finset.mem_range.mpr hm0)
    rw [← hse, h0, ← hIcc, add_comm]
  have hbound : ∀ i ∈ Finset.Icc 1 (m - 1),
      ‖∑ x : F, (χ (x ^ d - c)) ^ i‖
        ≤ ((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have him : i < m := by
      have := (Finset.mem_Icc.mp hi).2
      omega
    have hi0 : i ≠ 0 := Nat.ne_of_gt hi1
    rw [Finset.sum_congr rfl (fun x _ =>
      (MulChar.pow_apply' χ hi0 (x ^ d - c)).symm)]
    have hχi_ne : (χ ^ i) ≠ 1 := by
      intro h
      have hdvd : orderOf χ ∣ i := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [hχ] at hdvd
      have hle : m ≤ i := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcop' : Nat.Coprime (orderOf (χ ^ i)) d := by
      have hdvd : orderOf (χ ^ i) ∣ m := by
        rw [← hχ]
        exact orderOf_pow_dvd i
      exact hcop.coprime_dvd_left hdvd
    exact norm_sum_pow_sub_le rfl hχi_ne hψ hcop' hc
  have hS : ‖∑ i ∈ Finset.Icc 1 (m - 1), ∑ x : F, (χ (x ^ d - c)) ^ i‖
      ≤ ((m - 1 : ℕ) : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) := by
    calc ‖∑ i ∈ Finset.Icc 1 (m - 1), ∑ x : F, (χ (x ^ d - c)) ^ i‖
        ≤ ∑ i ∈ Finset.Icc 1 (m - 1), ‖∑ x : F, (χ (x ^ d - c)) ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 (m - 1),
            (((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) := Finset.sum_le_sum hbound
      _ = ((m - 1 : ℕ) : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) := by
          rw [Finset.sum_const, nsmul_eq_mul,
            show (Finset.Icc 1 (m - 1)).card = m - 1 from by
              rw [Icc_one_pred_eq_erase_range m hm0,
                Finset.card_erase_of_mem (Finset.mem_range.mpr hm0), Finset.card_range]]
  rw [hN, hsplit,
    show (Fintype.card F : ℂ) + ∑ i ∈ Finset.Icc 1 (m - 1), ∑ x : F, (χ (x ^ d - c)) ^ i
        - (Fintype.card F : ℂ)
      = ∑ i ∈ Finset.Icc 1 (m - 1), ∑ x : F, (χ (x ^ d - c)) ^ i by ring]
  calc ‖∑ i ∈ Finset.Icc 1 (m - 1), ∑ x : F, (χ (x ^ d - c)) ^ i‖
      ≤ ((m - 1 : ℕ) : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) := hS
    _ = ((m - 1) * (d - 1) : ℕ) * Real.sqrt (Fintype.card F) := by
        push_cast
        ring

end PowerFiber
end FormalDerivativeRiemann
