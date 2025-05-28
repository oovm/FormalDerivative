import FormalDerivativeRiemann.OddCharA2
import FormalDerivativeRiemann.OddCharPointCount

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 二次多项式的特征和与混合情形 `A_2`

本文件先证明两个标准求和：

* `sum_etaC_sq_sub`：`D ≠ 0` 时 `Σ_w η(w²−D) = −1`。
  证明：锥曲线 `{(w,u):u²=w²−D}` 与 `{(s,t):st=D}` 双射，
  后者有 `q−1` 个点；而点数 `= q + Σ_w η(w²−D)`（`card_pts_eq`）。
* `sum_etaC_quadratic`：`A ≠ 0`、判别式 `B²−4AC ≠ 0` 时
  `Σ_v η(Av²+Bv+C) = −η(A)`（配方 + 上一条）。

它们用于混合三次模 `A_2` 的仿射平面和计算。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- **锥曲线计数**：`Σ_w η(w²−D) = −1`（`D ≠ 0`）。 -/
theorem sum_etaC_sq_sub (hk : ringChar k ≠ 2) {D : k} (hD : D ≠ 0) :
    (∑ w : k, etaC k (w ^ 2 - D)) = -1 := by
  classical
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  -- 锥曲线点数 `q−1`
  have hcard : (univ.filter (fun p : k × k => p.2 ^ 2 = p.1 ^ 2 - D)).card
      = Fintype.card k - 1 := by
    have hbij : (univ.filter (fun p : k × k => p.2 ^ 2 = p.1 ^ 2 - D)).card
        = (univ.erase (0 : k)).card := by
      refine Finset.card_bij
        (fun p (_ : p ∈ univ.filter (fun p : k × k => p.2 ^ 2 = p.1 ^ 2 - D)) =>
          p.1 - p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter] at hp
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro hzero
        have hpe : p.1 = p.2 := sub_eq_zero.mp hzero
        have h' : p.2 ^ 2 - (p.2 ^ 2 - D) = 0 := sub_eq_zero.mpr (by rw [hpe] at hp; exact hp.2)
        have hD0 : D = 0 := by
          calc D = p.2 ^ 2 - (p.2 ^ 2 - D) := by ring
            _ = 0 := h'
        exact hD hD0
      · intro p hp q hq hpq
        rw [Finset.mem_filter] at hp hq
        have hs0 : p.1 - p.2 ≠ 0 := by
          intro hzero
          have hpe : p.1 = p.2 := sub_eq_zero.mp hzero
          have h' : p.2 ^ 2 - (p.2 ^ 2 - D) = 0 :=
            sub_eq_zero.mpr (by rw [hpe] at hp; exact hp.2)
          have hD0 : D = 0 := by
            calc D = p.2 ^ 2 - (p.2 ^ 2 - D) := by ring
              _ = 0 := h'
          exact hD hD0
        have hpD : (p.1 - p.2) * (p.1 + p.2) = D := by
          have h1 : p.1 ^ 2 = p.2 ^ 2 + D := by
            calc p.1 ^ 2 = (p.1 ^ 2 - D) + D := by ring
              _ = p.2 ^ 2 + D := by rw [← hp.2]
          calc (p.1 - p.2) * (p.1 + p.2) = p.1 ^ 2 - p.2 ^ 2 := by ring
            _ = D := by rw [h1]; ring
        have hqD : (q.1 - q.2) * (q.1 + q.2) = D := by
          have h1 : q.1 ^ 2 = q.2 ^ 2 + D := by
            calc q.1 ^ 2 = (q.1 ^ 2 - D) + D := by ring
              _ = q.2 ^ 2 + D := by rw [← hq.2]
          calc (q.1 - q.2) * (q.1 + q.2) = q.1 ^ 2 - q.2 ^ 2 := by ring
            _ = D := by rw [h1]; ring
        have hpsum : p.1 + p.2 = q.1 + q.2 := by
          have h1 : p.1 + p.2 = D / (p.1 - p.2) := by
            rw [eq_div_iff hs0, mul_comm]
            exact hpD
          have h2' : q.1 + q.2 = D / (p.1 - p.2) := by
            rw [eq_div_iff hs0, hpq, mul_comm]
            exact hqD
          rw [h1, h2']
        have hdiff : p.1 - p.2 = q.1 - q.2 := hpq
        have h2p : 2 * p.1 = 2 * q.1 := by
          calc 2 * p.1 = (p.1 + p.2) + (p.1 - p.2) := by ring
            _ = (q.1 + q.2) + (q.1 - q.2) := by rw [hpsum, hdiff]
            _ = 2 * q.1 := by ring
        have h2p2 : 2 * p.2 = 2 * q.2 := by
          calc 2 * p.2 = (p.1 + p.2) - (p.1 - p.2) := by ring
            _ = (q.1 + q.2) - (q.1 - q.2) := by rw [hpsum, hdiff]
            _ = 2 * q.2 := by ring
        exact Prod.ext (mul_left_cancel₀ h2 h2p) (mul_left_cancel₀ h2 h2p2)
      · intro s hs
        rw [Finset.mem_erase] at hs
        obtain ⟨hs0, -⟩ := hs
        refine ⟨((s + D / s) / 2, (D / s - s) / 2), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          field_simp
          ring
        · field_simp
          ring
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ (0 : k)), Finset.card_univ]
  -- 点数 = q + Ση
  have hpt := card_pts_eq (K := k) hk (fun w : k => w ^ 2 - D)
  rw [hcard] at hpt
  have hq1 : (1 : ℕ) ≤ Fintype.card k := Fintype.card_pos
  have hsub : ((Fintype.card k - 1 : ℕ) : ℤ) = (Fintype.card k : ℤ) - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  rw [hsub] at hpt
  have hsum : ((∑ x : k, quadraticChar k (x ^ 2 - D) : ℤ)) = -1 := by
    linarith [hpt]
  rw [show (∑ w : k, etaC k (w ^ 2 - D))
      = (((∑ x : k, quadraticChar k (x ^ 2 - D) : ℤ)) : ℂ) from by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl (fun x _ => etaC_apply (F := k) (x ^ 2 - D))]
  rw [hsum]
  norm_num

/-- **一般二次特征和**：`Σ_v η(Av²+Bv+C) = −η(A)`（`A≠0`、判别式非零）。 -/
theorem sum_etaC_quadratic (hk : ringChar k ≠ 2) {A B C : k} (hA : A ≠ 0)
    (hΔ : B ^ 2 - 4 * A * C ≠ 0) :
    (∑ v : k, etaC k (A * v ^ 2 + B * v + C)) = -etaC k A := by
  classical
  have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
  have h2A : (2 * A) ≠ 0 := mul_ne_zero h2 hA
  have h4A2 : (4 * A ^ 2) ≠ 0 := by
    have h4 : (4 : k) = 2 * 2 := by norm_num
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2 h2) (pow_ne_zero 2 hA)
  set D : k := (B ^ 2 - 4 * A * C) / (4 * A ^ 2) with hDdef
  have hD : D ≠ 0 := by
    rw [hDdef]
    exact div_ne_zero hΔ h4A2
  have hcomp : ∀ v : k, A * v ^ 2 + B * v + C
      = A * ((v + B / (2 * A)) ^ 2 - D) := by
    intro v
    rw [hDdef]
    have h4 : (4 : k) ≠ 0 := by
      have h : (4 : k) = 2 * 2 := by norm_num
      rw [h]
      exact mul_ne_zero h2 h2
    have e1' : ∀ X : k, X * (4 : k)⁻¹ * 16 = X * 4 := by
      intro X
      rw [mul_assoc, show (4 : k)⁻¹ * 16 = 4 by
        rw [show (16 : k) = 4 * 4 by norm_num, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]]
    have e2' : ∀ X : k, X * (4 : k)⁻¹ * 4 = X := by
      intro X
      rw [mul_assoc, inv_mul_cancel₀ h4, mul_one]
    field_simp [h2, hA, h2A, h4A2]
    ring
  have hstep : (∑ v : k, etaC k (A * v ^ 2 + B * v + C))
      = etaC k A * ∑ v : k, etaC k ((v + B / (2 * A)) ^ 2 - D) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun v _ => by rw [hcomp v, map_mul])
  have hbij : Function.Bijective (fun v : k => v + B / (2 * A)) := by
    refine ⟨?_, fun x => ⟨x - B / (2 * A), by ring⟩⟩
    intro u v huv
    have := congrArg (fun t => t - B / (2 * A)) huv
    simpa using this
  have hshift : (∑ v : k, etaC k ((v + B / (2 * A)) ^ 2 - D))
      = ∑ x : k, etaC k (x ^ 2 - D) :=
    Fintype.sum_bijective (fun v : k => v + B / (2 * A)) hbij _ _
      (fun v => rfl)
  rw [hstep, hshift, sum_etaC_sq_sub hk hD]
  ring

end FormalDerivativeRiemann
