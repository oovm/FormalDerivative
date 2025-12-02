import FormalDerivativeRiemann.KummerFermatBound
import FormalDerivativeRiemann.KummerThreePoint
import FormalDerivativeRiemann.BombieriTower
import FormalDerivativeRiemann.GaussJacobiModulus
import FormalDerivativeRiemann.DiagonalWeilBound

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 三点覆盖 `y^m = x(x−1)`：分子零点落在临界线（逻辑块 K2a）

K1 已证每个非平凡扭特征的 L 级数为一次多项式 `1 + A_1(φ)u`，
其中 `A_1(φ) = Σ_c φ(c(c−1)) = φ(−1)·J(φ,φ)`。本文件证明：

* `AQ_one_threePoint_eq`：`A_1(φ) = φ(−1)·jacobiSum φ φ`；
* `norm_AQ_one_threePoint`：`‖A_1(φ)‖ = √q`（Jacobi 和精确模长；需要 `m` 奇
  以保证 `φ² ≠ 1`）；
* 分子多项式 `LKpoly = ∏_{φ≠1}(1 + A_1(φ)u)` 的每个复零点满足 `‖u‖² = q⁻¹`；
* ζ 形式（有理函数）`zetaFunK = LKpoly(u)/((1−u)(1−qu))` 的非极点零点
  满足 `‖u‖² = q⁻¹` 与 `Re s = 1/2`（`u = q^{-s}`）。

幂级数闭式 `Z_C = LKpoly·(1−u)⁻¹(1−qu)⁻¹`（把有理函数接到点数 zeta 函数）
留作 K2b。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## `A_1` 的 Jacobi 和读数 -/

/-- **一次 Euler 系数**：`A_1(φ) = φ(−1)·J(φ,φ)`（`D = X(X−1)`）。 -/
theorem AQ_one_threePoint_eq (φ : MulChar kˣ ℂ) :
    AQ (kummerRes φ (X * (X - 1))) 1
      = kummerChar φ (-1) * jacobiSum (kummerChar φ) (kummerChar φ) := by
  classical
  rw [AQ, monicFinsetQ, Finset.sum_image (fun a _ b _ h => monicOfG_injective 1 h)]
  -- 把 `Fin 1 → k` 上的和换成 `k` 上的和
  have hterm : ∀ a : Fin 1 → k,
      kummerRes φ (X * (X - 1)) (monicOfG 1 a)
        = kummerChar φ (a 0) * kummerChar φ (1 + a 0) := by
    intro a
    rw [kummerRes_threePoint φ (monic_monicOfG 1 a)]
    congr 1
    · have : (monicOfG 1 a).eval 0 = a 0 := by
        simp [monicOfG]
      rw [this]
    · have : (monicOfG 1 a).eval 1 = 1 + a 0 := by
        simp [monicOfG]
      rw [this]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) k)
    (fun a : Fin 1 → k => kummerChar φ (a 0) * kummerChar φ (1 + a 0))
    (fun c : k => kummerChar φ c * kummerChar φ (1 + c)) (fun a => rfl)]
  -- 换元 `c ↦ −c` 并抽出 `φ(−1)`
  have hneg : (∑ c : k, kummerChar φ c * kummerChar φ (1 + c))
      = kummerChar φ (-1) * ∑ x : k, kummerChar φ x * kummerChar φ (1 - x) := by
    rw [Fintype.sum_equiv (Equiv.neg k)
      (fun c : k => kummerChar φ c * kummerChar φ (1 + c))
      (fun x : k => kummerChar φ (-x) * kummerChar φ (1 + (-x)))
      (fun c => by simp)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [show (-x : k) = -1 * x by ring, map_mul]
    ring
  rw [hneg, jacobiSum]

/-! ## `φ² ≠ 1` 与模长 -/

/-- `m` 奇、`φ^m = 1`、`φ ≠ 1` 时 `φ² ≠ 1`。 -/
theorem pow_two_ne_one_of_Xm (φ : MulChar kˣ ℂ) (hφ : φ ≠ 1)
    (hφm : φ ^ m = 1) (hm : Odd m) : φ ^ 2 ≠ 1 := by
  intro h2
  have hdvd2 : orderOf φ ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
  have hdvdm : orderOf φ ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hφm
  have hgcd : Nat.gcd 2 m = 1 := Nat.coprime_two_left.mpr hm
  have hg : orderOf φ ∣ Nat.gcd 2 m := Nat.dvd_gcd hdvd2 hdvdm
  rw [hgcd] at hg
  exact hφ (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hg))

/-- 零延拓保持平方非平凡。 -/
theorem kummerChar_sq_ne_one (φ : MulChar kˣ ℂ) (h2 : φ ^ 2 ≠ 1) :
    ((kummerChar φ : MulChar k ℂ)) ^ 2 ≠ 1 := by
  intro h
  apply h2
  apply MulChar.ext'
  intro a
  have hval : ((kummerChar φ : MulChar k ℂ) ^ 2) (a : k)
      = (1 : MulChar k ℂ) (a : k) := congrArg (fun χ : MulChar k ℂ => χ (a : k)) h
  rw [MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0), kummerChar_apply_unit,
    MulChar.one_apply (R := k) (R' := ℂ) (x := (a : k)) ⟨a, rfl⟩,
    ← MulChar.pow_apply' φ (by norm_num : (2 : ℕ) ≠ 0) a] at hval
  rw [hval, MulChar.one_apply (R := kˣ) (R' := ℂ) (x := a)
    (isUnit_iff_exists_inv.mpr ⟨a⁻¹, mul_inv_cancel a⟩)]

/-- **`A_1` 的精确模长**：`‖A_1(φ)‖ = √q`。 -/
theorem norm_AQ_one_threePoint (φ : MulChar kˣ ℂ) (hφ : φ ≠ 1)
    (hφm : φ ^ m = 1) (hm : Odd m) :
    ‖AQ (kummerRes φ (X * (X - 1))) 1‖ = Real.sqrt (Fintype.card k) := by
  classical
  obtain ⟨θ, hθ⟩ := Diagonal.exists_addChar_ne_one (F := k)
  have h2 : φ ^ 2 ≠ 1 := pow_two_ne_one_of_Xm φ hφ hφm hm
  have hk2 : ((kummerChar φ : MulChar k ℂ)) ^ 2 ≠ 1 := kummerChar_sq_ne_one φ h2
  have hkne : (kummerChar φ : MulChar k ℂ) ≠ 1 := by
    intro h
    apply hφ
    apply MulChar.ext'
    intro a
    have hval : (kummerChar φ : MulChar k ℂ) (a : k) = (1 : MulChar k ℂ) (a : k) :=
      congrArg (fun χ : MulChar k ℂ => χ (a : k)) h
    rw [kummerChar_apply_unit,
      MulChar.one_apply (R := k) (R' := ℂ) (x := (a : k)) ⟨a, rfl⟩] at hval
    rw [hval, MulChar.one_apply (R := kˣ) (R' := ℂ) (x := a)
      (isUnit_iff_exists_inv.mpr ⟨a⁻¹, mul_inv_cancel a⟩)]
  have hmulne : (kummerChar φ : MulChar k ℂ) * kummerChar φ ≠ 1 := by
    rw [← pow_two]
    exact hk2
  rw [AQ_one_threePoint_eq, norm_mul,
    PowerFiber.norm_apply_eq_one (χ := kummerChar φ) (a := (-1 : k)) (by norm_num),
    one_mul]
  exact norm_jacobiSum (kummerChar φ) (kummerChar φ) hkne hkne hmulne θ hθ

/-! ## 分子多项式与零点模长 -/

/-- 三点覆盖的分子：`∏_{φ≠1}(1 + A_1(φ)u)`。 -/
noncomputable def LKpoly : ℂ[X] :=
  ∏ φ ∈ (Finset.univ : Finset (Xm k m)).erase (oneXm k m),
    (1 + C (AQ (kummerRes φ.1 (X * (X - 1))) 1) * X)

/-- **分子零点的模长**：每个复零点满足 `‖u‖² = q⁻¹`。 -/
theorem LKpoly_eval_zero_normSq (hm : Odd m) (hm0 : 0 < m)
    {u : ℂ} (h : (LKpoly (k := k) (m := m)).eval u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ := by
  classical
  rw [LKpoly] at h
  rw [Polynomial.eval_prod] at h
  rw [Finset.prod_eq_zero_iff] at h
  obtain ⟨φ, hφmem, hφ0⟩ := h
  rw [Finset.mem_erase] at hφmem
  obtain ⟨hφne, -⟩ := hφmem
  have hφ1 : φ.1 ≠ 1 := by
    intro h1
    exact hφne (Subtype.ext h1)
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X] at hφ0
  have hzero : AQ (kummerRes φ.1 (X * (X - 1))) 1 * u = -1 := by
    linear_combination hφ0
  have hnorm : ‖AQ (kummerRes φ.1 (X * (X - 1))) 1‖ * ‖u‖ = 1 := by
    rw [← norm_mul, hzero, norm_neg, norm_one]
  have hqpos : (0 : ℝ) < Real.sqrt (Fintype.card k) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have hna : ‖AQ (kummerRes φ.1 (X * (X - 1))) 1‖ = Real.sqrt (Fintype.card k) :=
    norm_AQ_one_threePoint φ.1 hφ1 φ.2 hm
  have hu : ‖u‖ = 1 / Real.sqrt (Fintype.card k) := by
    rw [eq_div_iff hqpos.ne', mul_comm]
    rw [hna] at hnorm
    exact hnorm
  rw [hu, div_pow, one_pow, Real.sq_sqrt (by positivity), one_div]

/-! ## ζ 函数形式与 Riemann 假设 -/

/-- ζ 函数（有理函数形式）：`Z(u) = LKpoly(u)/((1−u)(1−qu))`。 -/
noncomputable def zetaFunK (u : ℂ) : ℂ :=
  (LKpoly (k := k) (m := m)).eval u / ((1 - u) * (1 - (Fintype.card k : ℂ) * u))

theorem zetaFunK_eq_zero_iff {u : ℂ} (hu : u ≠ 1)
    (huq : (Fintype.card k : ℂ) * u ≠ 1) :
    zetaFunK (k := k) (m := m) u = 0 ↔ (LKpoly (k := k) (m := m)).eval u = 0 := by
  unfold zetaFunK
  have hden : ((1 - u) * (1 - (Fintype.card k : ℂ) * u)) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr ?_)
    intro h
    exact huq (by linear_combination -h)
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hden
  · intro h
    exact Or.inl h

/-- **ζ 形式的 Riemann 假设**：非极点零点满足 `‖u‖² = q⁻¹`。 -/
theorem zetaFunK_zero_RH (hm : Odd m) (hm0 : 0 < m)
    {u : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunK (k := k) (m := m) u = 0) :
    ‖u‖ ^ 2 = (Fintype.card k : ℝ)⁻¹ :=
  LKpoly_eval_zero_normSq hm hm0 ((zetaFunK_eq_zero_iff hu huq).mp hZ)

/-- **ζ 形式的临界线**：`u = q^{-s}` 是非极点零点 ⇒ `Re s = 1/2`。 -/
theorem zetaFunK_critical_line (hm : Odd m) (hm0 : 0 < m)
    {u s : ℂ} (hu : u ≠ 1) (huq : (Fintype.card k : ℂ) * u ≠ 1)
    (hZ : zetaFunK (k := k) (m := m) u = 0)
    (hs : u = (Fintype.card k : ℂ) ^ (-s)) : s.re = 1 / 2 :=
  critical_line_of_root_normSq (by exact_mod_cast Fintype.one_lt_card)
    (zetaFunK_zero_RH hm hm0 hu huq hZ) hs

end Kummer
end FormalDerivativeRiemann
