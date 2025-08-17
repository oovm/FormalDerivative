import FormalDerivativeRiemann.SplitHyperplane

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 偶数次模：超平面和与首项系数

`SplitHyperplane` 的超平面求值只覆盖 `d = 2g+1`（奇数次模）。本文件补上偶数次
`d = 2g+2` 的情形——它是偶数次超椭圆模型 `y² = D`（`deg D = 2g+2`）的
首项系数计算的入口。

* `etaQ_pow_of_even`：`η(x)^d = 1`（`d` 偶、`x ≠ 0`）；
* `sum_psi_gauss_prod_even`：`Σ_s ψ(−s)∏_i G(s c_i) = −η(∏c)·G(1)^d`
  （奇数次时是 `η(∏c)·η(−1)·G(1)^{d+1}`；偶数次多出的负号来自
  `Σ_{s≠0}ψ(−s) = −1`）；
* `sum_hyperplane_value_even`：`d = 2g+2` 时
  `Σ_{Σc_iy_i=1}∏η(y_i) = −η(∏c)·η(−1)^{g+1}·q^g`，
  故模长为 `q^g`——与奇数次情形一致。
-/

namespace FormalDerivativeRiemann

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-- `η(x)^d = 1`（`d` 偶、`x ≠ 0`）。 -/
theorem etaQ_pow_of_even {d : ℕ} (hd : Even d) {x : F} (hx : x ≠ 0) :
    etaQ (F := F) x ^ d = 1 := by
  obtain ⟨k, hk⟩ := hd
  have h2 : etaQ (F := F) x ^ 2 = 1 := by
    rw [sq]
    exact etaQ_sq hx
  rw [hk, ← two_mul, pow_mul, h2, one_pow]

/-- **`F^×` 上的 `η` 幂和**：`Σ_{c≠0} η(c)^d =`（`d` 偶）`q − 1`，否则 `0`。

这是偶数次/奇数次消失性差异的唯一来源：`res(D, c·r̃) = c^d·res(D, r̃)` 中的
`η(c)^d` 在 `d` 偶时恒为 `1`，在 `d` 奇时求和抵消。 -/
theorem sum_etaQ_pow (d : ℕ) (hd : 0 < d) (hk : ringChar F ≠ 2) :
    (∑ c ∈ (Finset.univ : Finset F).erase 0, etaQ (F := F) c ^ d)
      = if Even d then ((Fintype.card F : ℂ) - 1) else 0 := by
  classical
  by_cases hpar : Even d
  · rw [if_pos hpar]
    have h1 : ∀ c ∈ (Finset.univ : Finset F).erase 0, etaQ (F := F) c ^ d = 1 := by
      intro c hc
      exact etaQ_pow_of_even hpar (Finset.mem_erase.mp hc).1
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem
      (Finset.mem_univ 0), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero))]
    ring
  · rw [if_neg hpar]
    have hodd : Odd d := Nat.not_even_iff_odd.mp hpar
    have h1 : ∀ c ∈ (Finset.univ : Finset F).erase 0, etaQ (F := F) c ^ d = etaQ c :=
      fun c _ => etaQ_pow_of_odd hodd c
    rw [Finset.sum_congr rfl h1, sum_etaQ_erase_zero hk]

/-- **偶数次的 Gauss 和乘积求和**：`Σ_s ψ(−s)∏_i G(s c_i) = −η(∏c)·G(1)^d`。 -/
theorem sum_psi_gauss_prod_even {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hk : ringChar F ≠ 2)
    {d : ℕ} (hd : Even d) (hd0 : 0 < d) {c : Fin d → F} (hc : ∀ i, c i ≠ 0) :
    (∑ s : F, ψ (-s) * ∏ i, qGauss ψ (s * c i))
      = -(etaQ (F := F) (∏ i, c i)) * (qGauss ψ 1) ^ d := by
  classical
  have hz : ∀ s : F, s = 0 → ψ (-s) * ∏ i, qGauss ψ (s * c i) = 0 := by
    intro s hs
    have hzero : ∏ i, qGauss ψ (s * c i) = 0 := by
      rw [hs]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd0⟩) ?_
      rw [zero_mul, qGauss_zero ψ hk]
    rw [hzero, mul_zero]
  have hterm : ∀ s : F, s ≠ 0 →
      ψ (-s) * ∏ i, qGauss ψ (s * c i)
        = (etaQ (F := F) (∏ i, c i) * (qGauss ψ 1) ^ d) * ψ (-s) := by
    intro s hs
    have hstep : ∀ i : Fin d, qGauss ψ (s * c i) = etaQ (s * c i) * qGauss ψ 1 :=
      fun i => qGauss_eq_eta_mul ψ (mul_ne_zero hs (hc i))
    have hprodc : (∏ i : Fin d, etaQ (s * c i)) = etaQ (F := F) (∏ i, c i) := by
      rw [← etaQ_prod]
      rw [show (∏ i : Fin d, s * c i) = s ^ d * ∏ i, c i from by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      rw [etaQ_mul, etaQ_pow, etaQ_pow_of_even hd hs, one_mul]
    calc ψ (-s) * ∏ i, qGauss ψ (s * c i)
        = ψ (-s) * ∏ i, (etaQ (s * c i) * qGauss ψ 1) := by
          rw [Finset.prod_congr rfl fun i _ => hstep i]
      _ = ψ (-s) * ((∏ i, etaQ (s * c i)) * (qGauss ψ 1) ^ d) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ψ (-s) * (etaQ (F := F) (∏ i, c i) * (qGauss ψ 1) ^ d) := by rw [hprodc]
      _ = (etaQ (F := F) (∏ i, c i) * (qGauss ψ 1) ^ d) * ψ (-s) := by ring
  rw [← Finset.sum_erase (s := (Finset.univ : Finset F))
    (f := fun s => ψ (-s) * ∏ i, qGauss ψ (s * c i)) (a := 0) (hz 0 rfl)]
  rw [Finset.sum_congr rfl fun s hs => hterm s (Finset.mem_erase.mp hs).1]
  rw [← Finset.mul_sum]
  have hsum : (∑ s ∈ (Finset.univ : Finset F).erase 0, ψ (-s)) = -1 := by
    have h := sum_psi_erase_zero (ψ := ψ) hψ (a := -1) (by norm_num)
    simpa using h
  rw [hsum]
  ring

/-- **偶数次超平面和的值**：`d = 2g+2` 时
`Σ_{Σc_iy_i=1} ∏η(y_i) = −η(∏c)·η(−1)^{g+1}·q^g`。 -/
theorem sum_hyperplane_value_even {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hk : ringChar F ≠ 2)
    {d g : ℕ} (hdg : d = 2 * g + 2) {c : Fin d → F} (hc : ∀ i, c i ≠ 0) :
    (∑ y : Fin d → F, if ∑ i, c i * y i = 1 then ∏ i, etaQ (y i) else 0)
      = -(etaQ (F := F) (∏ i, c i)) * (etaQ (F := F) (-1)) ^ (g + 1)
          * (Fintype.card F : ℂ) ^ g := by
  have hd : Even d := ⟨g + 1, by omega⟩
  have hd0 : 0 < d := by omega
  rw [sum_hyperplane_prod_eta ψ hψ, sum_psi_gauss_prod_even hψ hk hd hd0 hc]
  set A := etaQ (F := F) (∏ i, c i) with hA
  set B := etaQ (F := F) (-1) with hBdef
  set Q := (Fintype.card F : ℂ) with hQdef
  have hsq : qGauss ψ 1 * qGauss ψ 1 = B * Q := by
    rw [show qGauss ψ 1 * qGauss ψ 1 = qGauss ψ 1 ^ 2 from (sq _).symm, qGauss_sq ψ hψ hk]
  have hQpos : Q ≠ 0 := by
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    simp only [hQdef]
    exact_mod_cast hpos.ne'
  have hG : (qGauss ψ 1) ^ d = B ^ (g + 1) * Q ^ (g + 1) := by
    rw [hdg, show 2 * g + 2 = 2 * (g + 1) from by ring, pow_mul, pow_two, hsq, mul_pow]
  rw [hG]
  field_simp
  ring

end FormalDerivativeRiemann
