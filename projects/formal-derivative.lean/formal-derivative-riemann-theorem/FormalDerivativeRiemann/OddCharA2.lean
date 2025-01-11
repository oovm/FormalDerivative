import FormalDerivativeRiemann.OddCharEuler
import Mathlib.NumberTheory.JacobiSum.Basic

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 二次系数 `A_2 = q`

对奇特征有限域 `k`（`q = #k`）与三点特征 `χ(P) = η(-1)^{deg P} ∏_{t∈{0,1,2}} η(P(t))`，
本文件证明二次项 `A_2 = Σ_{deg f = 2, f 首一} χ(f) = q`。

证明：把 `f = X² + a₀ + a₁X` 的三个取值记作
`u = a₀`、`v = 1 + a₀ + a₁`、`w = 4 + a₀ + 2a₁ = 2v + 2 - u`。
换元 `(a₀,a₁) ↦ (u,v)` 后

`A_2 = Σ_v η(v) · J(2v+2)`，其中 `J(c) = Σ_u η(u)η(c-u)`。

`c ≠ 0` 时 `J(c) = J(1) = -η(-1)`（Jacobi 和，`jacobiSum_nontrivial_inv`），
`c = 0` 时 `J(0) = η(-1)(q-1)`。再由 `Σ_{v ≠ -1} η(v) = -η(-1)` 得

`A_2 = η(-1)²(q-1) + η(-1)² = q`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial MulChar
open scoped BigOperators

section A2

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 二次特征的基本求和 -/

/-- 非零元素的二次特征平方为 `1`。 -/
theorem etaC_sq_eq_one (u : k) (hu : u ≠ 0) : etaC k u * etaC k u = 1 := by
  rw [etaC_apply]
  rcases quadraticChar_dichotomy hu with h | h <;> rw [h] <;> norm_num

/-- `Σ_u η(u)² = q - 1`。 -/
theorem sum_etaC_sq : (∑ u : k, etaC k u * etaC k u) = (Fintype.card k - 1 : ℂ) := by
  classical
  have h : ∀ u : k, etaC k u * etaC k u = 1 - (if u = 0 then (1 : ℂ) else 0) := by
    intro u
    by_cases hu : u = 0
    · subst hu
      rw [etaC_apply, MulChar.map_zero]
      norm_num
    · rw [etaC_sq_eq_one u hu, if_neg hu]
      ring
  rw [Finset.sum_congr rfl fun u _ => h u, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_ite_eq', if_pos (Finset.mem_univ 0)]
  simp

/-- 复值二次特征不是平凡特征。 -/
theorem etaC_ne_one (hk : ringChar k ≠ 2) : etaC k ≠ 1 := by
  have h := quadraticChar_ne_one (F := k) hk
  rwa [show etaC k = (quadraticChar k).ringHomComp (Int.castRingHom ℂ) from rfl,
    MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))]

/-- `η⁻¹ = η`。 -/
theorem etaC_inv_self : (etaC k)⁻¹ = etaC k :=
  inv_eq_of_mul_eq_one_right (etaC_mul_self (F := k))

/-- Jacobi 和：`J(η,η) = -η(-1)`。 -/
theorem jacobiSum_etaC_self (hk : ringChar k ≠ 2) :
    jacobiSum (etaC k) (etaC k) = -etaC k (-1) := by
  have h := jacobiSum_nontrivial_inv (F := k) (R := ℂ) (etaC_ne_one hk)
  rwa [etaC_inv_self] at h

/-- `c ≠ 0` 时 `Σ_u η(u)η(c-u) = -η(-1)`。 -/
theorem sum_etaC_mul_etaC_sub_ne_zero (hk : ringChar k ≠ 2) {c : k} (hc : c ≠ 0) :
    (∑ u : k, etaC k u * etaC k (c - u)) = -etaC k (-1) := by
  have h1 : (∑ u : k, etaC k u * etaC k (c - u))
      = ∑ w : k, etaC k (c * w) * etaC k (c - c * w) :=
    (Equiv.sum_comp (Equiv.mulLeft₀ c hc)
      (fun u : k => etaC k u * etaC k (c - u))).symm
  have h2 : ∀ w : k, etaC k (c * w) * etaC k (c - c * w) = etaC k w * etaC k (1 - w) := by
    intro w
    rw [show c - c * w = c * (1 - w) by ring, map_mul, map_mul]
    calc etaC k c * etaC k w * (etaC k c * etaC k (1 - w))
        = etaC k c * etaC k c * (etaC k w * etaC k (1 - w)) := by ring
      _ = etaC k w * etaC k (1 - w) := by rw [etaC_sq_eq_one c hc, one_mul]
  rw [h1, Finset.sum_congr rfl fun w _ => h2 w]
  have hj := jacobiSum_etaC_self (k := k) hk
  rwa [jacobiSum] at hj

/-- `c = 0` 时 `Σ_u η(u)η(0-u) = η(-1)(q-1)`。 -/
theorem sum_etaC_mul_etaC_sub_zero :
    (∑ u : k, etaC k u * etaC k (0 - u)) = etaC k (-1) * (Fintype.card k - 1 : ℂ) := by
  have h : ∀ u : k, etaC k u * etaC k (0 - u) = etaC k (-1) * (etaC k u * etaC k u) := by
    intro u
    rw [zero_sub, show -(u) = (-1) * u by ring, map_mul]
    ring
  rw [Finset.sum_congr rfl fun u _ => h u, ← Finset.mul_sum, sum_etaC_sq]

/-! ## 展开首一二次多项式 -/

/-- `monicOfG 2 a` 在任意点的取值。 -/
theorem eval_monicOfG_two (a : Fin 2 → k) (t : k) :
    (monicOfG 2 a).eval t = t ^ 2 + a 0 + a 1 * t := by
  simp [monicOfG, Fin.sum_univ_two]
  ring

/-- 二次首一多项式的三点特征，化成三个取值之积。 -/
theorem chiQC_monicOfG_two (a : Fin 2 → k) :
    chiQC k (monicOfG 2 a)
      = etaC k (a 0) * etaC k (1 + a 0 + a 1) * etaC k (4 + a 0 + 2 * a 1) := by
  have hsq : quadraticChar k (-1) ^ 2 = 1 := by
    rcases quadraticChar_dichotomy (a := (-1 : k)) (by norm_num) with h | h <;> rw [h] <;> norm_num
  unfold chiQC chiQ
  rw [natDegree_monicOfG, eval_monicOfG_two, eval_monicOfG_two, eval_monicOfG_two, hsq]
  push_cast
  simp only [etaC_apply]
  ring

/-! ## 主定理 -/

/-- **`A_2 = q`**：首一二次多项式的三点特征和等于基域大小。 -/
theorem AQ_two (hk : ringChar k ≠ 2) : AQ (chiQC k) 2 = (Fintype.card k : ℂ) := by
  classical
  -- 展开成 `k × k` 上的求和
  have hexp : AQ (chiQC k) 2
      = ∑ p : k × k, etaC k p.1 * etaC k (1 + p.1 + p.2) * etaC k (4 + p.1 + 2 * p.2) := by
    rw [AQ, monicFinsetQ, Finset.sum_image (fun a _ b _ h => monicOfG_injective 2 h)]
    refine Fintype.sum_equiv (finTwoArrowEquiv k) (fun a : Fin 2 → k => chiQC k (monicOfG 2 a))
      (fun p : k × k => etaC k p.1 * etaC k (1 + p.1 + p.2) * etaC k (4 + p.1 + 2 * p.2)) ?_
    intro a
    simpa using chiQC_monicOfG_two a
  rw [hexp, Fintype.sum_prod_type]
  -- 逐行换元 `a₁ ↦ v = 1 + a₀ + a₁`
  have hrow : ∀ a₀ : k,
      (∑ a₁ : k, etaC k a₀ * etaC k (1 + a₀ + a₁) * etaC k (4 + a₀ + 2 * a₁))
        = ∑ v : k, etaC k a₀ * etaC k v * etaC k (2 * v + 2 - a₀) := by
    intro a₀
    have h1 : (∑ a₁ : k, etaC k a₀ * etaC k (1 + a₀ + a₁) * etaC k (4 + a₀ + 2 * a₁))
        = ∑ a₁ : k, etaC k a₀ * etaC k (1 + a₀ + a₁)
            * etaC k (2 * (1 + a₀ + a₁) + 2 - a₀) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [show 4 + a₀ + 2 * a₁ = 2 * (1 + a₀ + a₁) + 2 - a₀ by ring]
    rw [h1]
    exact Equiv.sum_comp (Equiv.addLeft (1 + a₀))
      (fun v : k => etaC k a₀ * etaC k v * etaC k (2 * v + 2 - a₀))
  simp_rw [hrow]
  rw [Finset.sum_comm]
  -- 内层是 Jacobi 型求和
  have hinner : ∀ v : k, (∑ a₀ : k, etaC k a₀ * etaC k v * etaC k (2 * v + 2 - a₀))
      = etaC k v * (∑ a₀ : k, etaC k a₀ * etaC k (2 * v + 2 - a₀)) := by
    intro v
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    ring
  simp_rw [hinner]
  have htwo : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have hJ : ∀ v : k, (∑ a₀ : k, etaC k a₀ * etaC k (2 * v + 2 - a₀))
      = if v = -1 then etaC k (-1) * (Fintype.card k - 1 : ℂ) else -etaC k (-1) := by
    intro v
    by_cases hv : v = -1
    · subst hv
      rw [if_pos rfl, show (2 : k) * (-1) + 2 = 0 by ring]
      exact sum_etaC_mul_etaC_sub_zero
    · rw [if_neg hv]
      apply sum_etaC_mul_etaC_sub_ne_zero hk
      intro h
      apply hv
      have h2 : (2 : k) * (v + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact absurd h3 htwo
      · linear_combination h3
  simp_rw [hJ]
  -- 拆分 `v = -1` 与其余
  have hcompl : (∑ v ∈ (Finset.univ : Finset k).erase (-1), etaC k v) = -etaC k (-1) := by
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset k)) (f := etaC k)
      (Finset.mem_univ (-1))
    have h0 : (∑ v : k, etaC k v) = 0 := by
      have h := quadraticChar_sum_zero (F := k) hk
      have h' : ((∑ v : k, quadraticChar k v : ℤ) : ℂ) = 0 := by rw [h]; norm_num
      rwa [Int.cast_sum] at h'
    rw [h0] at hsplit
    linear_combination hsplit
  have hsingle : (∑ v : k, etaC k v
        * (if v = -1 then etaC k (-1) * (Fintype.card k - 1 : ℂ) else -etaC k (-1)))
      = etaC k (-1) * (etaC k (-1) * (Fintype.card k - 1 : ℂ))
        + (∑ v ∈ (Finset.univ : Finset k).erase (-1), etaC k v) * (-etaC k (-1)) := by
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset k))
      (f := fun v => etaC k v
        * (if v = -1 then etaC k (-1) * (Fintype.card k - 1 : ℂ) else -etaC k (-1)))
      (Finset.mem_univ (-1))
    have herase : (∑ v ∈ (Finset.univ : Finset k).erase (-1),
          etaC k v * (if v = -1 then etaC k (-1) * (Fintype.card k - 1 : ℂ)
            else -etaC k (-1)))
        = (∑ v ∈ (Finset.univ : Finset k).erase (-1), etaC k v) * (-etaC k (-1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Finset.mem_erase] at hv
      rw [if_neg (by simpa using hv.1)]
    rw [← hsplit, herase, if_pos rfl]
    ring
  rw [hsingle, hcompl]
  have h1 : etaC k (-1) * etaC k (-1) = 1 := etaC_sq_eq_one (-1) (by norm_num)
  have hpos : 1 ≤ Fintype.card k := Fintype.card_pos
  calc etaC k (-1) * (etaC k (-1) * (Fintype.card k - 1 : ℂ))
        + (-etaC k (-1)) * (-etaC k (-1))
      = (etaC k (-1) * etaC k (-1)) * (Fintype.card k - 1 : ℂ)
        + etaC k (-1) * etaC k (-1) := by ring
    _ = (Fintype.card k - 1 : ℂ) + 1 := by rw [h1]; ring
    _ = (Fintype.card k : ℂ) := by
        have hpos : 1 ≤ Fintype.card k := Fintype.card_pos
        push_cast
        ring

end A2
