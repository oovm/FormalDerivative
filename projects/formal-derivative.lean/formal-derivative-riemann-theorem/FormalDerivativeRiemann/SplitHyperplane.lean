import FormalDerivativeRiemann.QuadraticGaussSum
import Mathlib.Algebra.BigOperators.Pi

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 超平面特征和 = Gauss 和乘积

设 `F` 是奇特征有限域，`c : Fin d → F`，`ψ ≠ 1` 为非平凡加性特征。本文件证明

`Σ_{y : Σ_i c_i y_i = 1} ∏_i η(y_i) = (1/q)·Σ_s ψ(−s)·∏_i G(s c_i)`，

其中 `G(t) = qGauss ψ t = Σ_x η(x)ψ(tx)`（`QuadraticGaussSum`）。

证明是三段式：指示函数用 δ 函数展开
`1_{L=1} = (1/q)Σ_s ψ(s(L−1))`（`delta_sum`，来自 `AddChar.sum_mulShift`），
交换求和次序，再把 `∏_i η(y_i)ψ(s c_i y_i)` 对各 `y_i` 独立求和
（`Fintype.prod_sum`），即得 Gauss 和的乘积。
-/

namespace FormalDerivativeRiemann

open Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {p : ℕ} [Fact p.Prime] [CharP F p]

/-! ## 加性特征与 δ 函数 -/

/-- 加性特征把有限和变成有限积。 -/
theorem AddChar.map_finset_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **δ 函数**：`(1/q)·Σ_s ψ(s·x) = if x = 0 then 1 else 0`。 -/
theorem delta_sum (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (x : F) :
    (1 / (Fintype.card F : ℂ)) * ∑ s : F, ψ (s * x) = if x = 0 then 1 else 0 := by
  classical
  have h := AddChar.sum_mulShift (ψ := ψ) x (AddChar.IsPrimitive.of_ne_one hψ)
  rw [h]
  split_ifs with hx
  · have hq : (Fintype.card F : ℂ) ≠ 0 := by
      have hpos : 0 < Fintype.card F := Fintype.card_pos
      exact_mod_cast hpos.ne'
    field_simp
  · ring

/-! ## 超平面和 -/

/-- **超平面特征和**：指示函数用 δ 展开后逐坐标分解为 Gauss 和之积。 -/
theorem sum_hyperplane_prod_eta (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) {d : ℕ} (c : Fin d → F) :
    (∑ y : Fin d → F, if ∑ i, c i * y i = 1 then ∏ i, etaQ (y i) else 0)
      = (1 / (Fintype.card F : ℂ)) * ∑ s : F, ψ (-s) * ∏ i, qGauss ψ (s * c i) := by
  classical
  -- 第一步：指示函数 → δ 函数
  have hstep : ∀ y : Fin d → F,
      (if ∑ i, c i * y i = 1 then ∏ i, etaQ (y i) else 0)
        = (∏ i, etaQ (y i)) * ((1 / (Fintype.card F : ℂ)) *
            ∑ s : F, ψ (s * (∑ i, c i * y i - 1))) := by
    intro y
    rw [delta_sum ψ hψ (∑ i, c i * y i - 1)]
    by_cases h : ∑ i, c i * y i = 1
    · rw [if_pos h, if_pos (by rw [h, sub_self]), mul_one]
    · rw [if_neg h, if_neg (sub_ne_zero.mpr h), mul_zero]
  -- 第三步的准备：逐 s 分解
  have hfac : ∀ s : F, (∑ y : Fin d → F,
        (∏ i, etaQ (y i)) * ψ (s * (∑ i, c i * y i - 1)))
      = ψ (-s) * ∏ i, qGauss ψ (s * c i) := by
    intro s
    have hL : ∀ y : Fin d → F,
        ψ (s * (∑ i, c i * y i - 1)) = ψ (-s) * ∏ i, ψ (s * c i * y i) := by
      intro y
      have hsplit : s * (∑ i, c i * y i - 1) = s * (∑ i, c i * y i) + (-s) := by ring
      rw [hsplit, AddChar.map_add_eq_mul]
      rw [show s * (∑ i, c i * y i) = ∑ i, s * c i * y i from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring]
      rw [AddChar.map_finset_sum, mul_comm]
    calc (∑ y : Fin d → F, (∏ i, etaQ (y i)) * ψ (s * (∑ i, c i * y i - 1)))
        = ∑ y : Fin d → F, ψ (-s) * ∏ i, (etaQ (y i) * ψ (s * c i * y i)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hL y, Finset.prod_mul_distrib]
          ring
      _ = ψ (-s) * ∑ y : Fin d → F, ∏ i, (etaQ (y i) * ψ (s * c i * y i)) := by
          rw [Finset.mul_sum]
      _ = ψ (-s) * ∏ i, ∑ x : F, (etaQ x * ψ (s * c i * x)) := by
          rw [Fintype.prod_sum]
      _ = ψ (-s) * ∏ i, qGauss ψ (s * c i) := by
          rfl
  calc (∑ y : Fin d → F, if ∑ i, c i * y i = 1 then ∏ i, etaQ (y i) else 0)
      = ∑ y : Fin d → F, (∏ i, etaQ (y i)) * ((1 / (Fintype.card F : ℂ)) *
          ∑ s : F, ψ (s * (∑ i, c i * y i - 1))) := Finset.sum_congr rfl fun y _ => hstep y
    _ = (1 / (Fintype.card F : ℂ)) * ∑ y : Fin d → F, ∑ s : F,
          (∏ i, etaQ (y i)) * ψ (s * (∑ i, c i * y i - 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [show (∏ i, etaQ (y i)) * ((1 / (Fintype.card F : ℂ)) *
              ∑ s : F, ψ (s * (∑ i, c i * y i - 1)))
            = (1 / (Fintype.card F : ℂ)) * ((∏ i, etaQ (y i)) *
              ∑ s : F, ψ (s * (∑ i, c i * y i - 1))) by ring]
        rw [Finset.mul_sum]
    _ = (1 / (Fintype.card F : ℂ)) * ∑ s : F, ∑ y : Fin d → F,
          (∏ i, etaQ (y i)) * ψ (s * (∑ i, c i * y i - 1)) := by
        rw [Finset.sum_comm]
    _ = (1 / (Fintype.card F : ℂ)) * ∑ s : F, ψ (-s) * ∏ i, qGauss ψ (s * c i) := by
        rw [Finset.sum_congr rfl fun s _ => hfac s]

/-! ## 求值：`Σ_s ψ(−s)∏_i G(s c_i) = η(∏c)·η(−1)·G(1)^{d+1}` -/

/-- `η` 对有限积可乘。 -/
theorem etaQ_prod {ι : Type*} (s : Finset ι) (f : ι → F) :
    etaQ (∏ i ∈ s, f i) = ∏ i ∈ s, etaQ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [etaQ]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, etaQ_mul, ih]

/-- `η(−x) = η(−1)·η(x)`。 -/
theorem etaQ_neg (x : F) : etaQ (F := F) (-x) = etaQ (F := F) (-1) * etaQ (F := F) x := by
  rw [← etaQ_mul, neg_one_mul]

/-- `η(x^n) = η(x)^n`。 -/
theorem etaQ_pow (x : F) (n : ℕ) : etaQ (F := F) (x ^ n) = (etaQ (F := F) x) ^ n := by
  induction n with
  | zero => simp [etaQ]
  | succ n ih => rw [pow_succ, pow_succ, etaQ_mul, ih]

/-- 奇次幂：`η(x)^d = η(x)`（`d` 奇）。 -/
theorem etaQ_pow_of_odd {d : ℕ} (hd : Odd d) (x : F) : etaQ x ^ d = etaQ x := by
  by_cases hx : x = 0
  · rw [hx, etaQ_zero]
    exact zero_pow hd.pos.ne'
  · have h2 : etaQ x * etaQ x = 1 := etaQ_sq hx
    have hcases : etaQ x = 1 ∨ etaQ x = -1 := by
      have hzero : (etaQ x - 1) * (etaQ x + 1) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp hzero with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hcases with h | h
    · rw [h, one_pow]
    · rw [h, hd.neg_one_pow]

/-- `G(1) = Σ_{x≠0} η(x)ψ(x)`。 -/
theorem qGauss_one_eq_sum_erase {ψ : AddChar F ℂ} (hk : ringChar F ≠ 2) :
    qGauss ψ 1
      = ∑ x ∈ (Finset.univ : Finset F).erase 0, etaQ x * ψ x := by
  rw [qGauss, ← Finset.sum_erase (s := (Finset.univ : Finset F))
    (f := fun x => etaQ x * ψ (1 * x)) (a := 0) (by rw [etaQ_zero]; ring)]
  exact Finset.sum_congr rfl fun x _ => by rw [one_mul]

/-- `Σ_{s≠0} ψ(−s)η(s) = η(−1)·G(1)`。 -/
theorem sum_psi_neg_mul_eta {ψ : AddChar F ℂ} (hk : ringChar F ≠ 2) :
    (∑ s ∈ (Finset.univ : Finset F).erase 0, ψ (-s) * etaQ s)
      = etaQ (F := F) (-1) * qGauss ψ 1 := by
  classical
  have himg : Finset.image (fun t : F => -t) ((Finset.univ : Finset F).erase 0)
      = (Finset.univ : Finset F).erase 0 := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact neg_ne_zero.mpr ht
    · intro hy
      exact ⟨-y, neg_ne_zero.mpr hy, neg_neg y⟩
  rw [← himg, Finset.sum_image (fun a _ b _ h => neg_injective h)]
  calc (∑ x ∈ (Finset.univ : Finset F).erase 0, ψ (-(-x)) * etaQ (-x))
      = ∑ x ∈ (Finset.univ : Finset F).erase 0, etaQ (F := F) (-1) * (etaQ x * ψ x) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [neg_neg, etaQ_neg]
        ring
    _ = etaQ (F := F) (-1) * ∑ x ∈ (Finset.univ : Finset F).erase 0, etaQ x * ψ x := by
        rw [Finset.mul_sum]
    _ = etaQ (F := F) (-1) * qGauss ψ 1 := by rw [qGauss_one_eq_sum_erase hk]

/-- **求值**：`Σ_s ψ(−s)∏_i G(s c_i) = η(∏c)·η(−1)·G(1)^{d+1}`
（`d` 奇、`c_i ≠ 0`）。 -/
theorem sum_psi_gauss_prod {ψ : AddChar F ℂ} (hk : ringChar F ≠ 2)
    {d : ℕ} (hd : Odd d) {c : Fin d → F} (hc : ∀ i, c i ≠ 0) :
    (∑ s : F, ψ (-s) * ∏ i, qGauss ψ (s * c i))
      = etaQ (F := F) (∏ i, c i) * etaQ (F := F) (-1) * (qGauss ψ 1) ^ (d + 1) := by
  classical
  have hz : ∀ s : F, s = 0 → ψ (-s) * ∏ i, qGauss ψ (s * c i) = 0 := by
    intro s hs
    have hzero : ∏ i, qGauss ψ (s * c i) = 0 := by
      rw [hs]
      refine Finset.prod_eq_zero (Finset.mem_univ ⟨0, hd.pos⟩) ?_
      rw [zero_mul, qGauss_zero ψ hk]
    rw [hzero, mul_zero]
  have hterm : ∀ s : F, s ≠ 0 →
      ψ (-s) * ∏ i, qGauss ψ (s * c i)
        = (etaQ (F := F) (∏ i, c i) * (qGauss ψ 1) ^ d) * (ψ (-s) * etaQ s) := by
    intro s hs
    have hstep : ∀ i : Fin d, qGauss ψ (s * c i) = etaQ (s * c i) * qGauss ψ 1 :=
      fun i => qGauss_eq_eta_mul ψ (mul_ne_zero hs (hc i))
    have hprodc : (∏ i : Fin d, etaQ (s * c i)) = etaQ s * etaQ (F := F) (∏ i, c i) := by
      rw [← etaQ_prod]
      rw [show (∏ i : Fin d, s * c i) = s ^ d * ∏ i, c i from by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      rw [etaQ_mul, etaQ_pow, etaQ_pow_of_odd hd]
    calc ψ (-s) * ∏ i, qGauss ψ (s * c i)
        = ψ (-s) * ∏ i, (etaQ (s * c i) * qGauss ψ 1) := by
          rw [Finset.prod_congr rfl fun i _ => hstep i]
      _ = ψ (-s) * ((∏ i, etaQ (s * c i)) * (qGauss ψ 1) ^ d) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ψ (-s) * ((etaQ s * etaQ (F := F) (∏ i, c i)) * (qGauss ψ 1) ^ d) := by
          rw [hprodc]
      _ = (etaQ (F := F) (∏ i, c i) * (qGauss ψ 1) ^ d) * (ψ (-s) * etaQ s) := by ring
  rw [← Finset.sum_erase (s := (Finset.univ : Finset F))
    (f := fun s => ψ (-s) * ∏ i, qGauss ψ (s * c i)) (a := 0) (hz 0 rfl)]
  rw [Finset.sum_congr rfl fun s hs => hterm s (Finset.mem_erase.mp hs).1]
  rw [← Finset.mul_sum, sum_psi_neg_mul_eta hk]
  rw [show (qGauss ψ 1) ^ (d + 1) = (qGauss ψ 1) ^ d * qGauss ψ 1 from by rw [pow_succ]]
  ring

/-- **超平面和的值**：`d = 2g+1` 时 `Σ_{Σc_iy_i=1} ∏η(y_i) = η(∏c)·η(−1)^g·q^g`。 -/
theorem sum_hyperplane_value {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (hk : ringChar F ≠ 2)
    {d g : ℕ} (hdg : d = 2 * g + 1) {c : Fin d → F} (hc : ∀ i, c i ≠ 0) :
    (∑ y : Fin d → F, if ∑ i, c i * y i = 1 then ∏ i, etaQ (y i) else 0)
      = etaQ (F := F) (∏ i, c i) * (etaQ (F := F) (-1)) ^ g * (Fintype.card F : ℂ) ^ g := by
  have hd : Odd d := ⟨g, by omega⟩
  rw [sum_hyperplane_prod_eta ψ hψ, sum_psi_gauss_prod hk hd hc]
  set A := etaQ (F := F) (∏ i, c i) with hA
  set B := etaQ (F := F) (-1) with hBdef
  set Q := (Fintype.card F : ℂ) with hQdef
  have hsq : qGauss ψ 1 * qGauss ψ 1 = B * Q := by
    rw [show qGauss ψ 1 * qGauss ψ 1 = qGauss ψ 1 ^ 2 from (sq _).symm, qGauss_sq ψ hψ hk]
  have hB2 : B * B = 1 := etaQ_sq (neg_ne_zero.mpr one_ne_zero)
  have hQpos : Q ≠ 0 := by
    have hpos : 0 < Fintype.card F := Fintype.card_pos
    simp only [hQdef]
    exact_mod_cast hpos.ne'
  have hBpow : B ^ (g + 2) = B ^ g := by
    have : g + 2 = g + 2 := rfl
    rw [show B ^ (g + 2) = B ^ g * B ^ 2 from by rw [pow_add]]
    rw [show B ^ 2 = 1 from by rw [sq]; exact hB2, mul_one]
  have hG : (qGauss ψ 1) ^ (d + 1) = B ^ (g + 1) * Q ^ (g + 1) := by
    rw [show d + 1 = 2 * (g + 1) from by omega, pow_mul, show (2 : ℕ) = 2 from rfl,
      pow_two, hsq, mul_pow]
  rw [hG]
  have hBmul : B * B ^ (g + 1) = B ^ g := by
    rw [pow_succ' B g, ← mul_assoc, hB2, one_mul]
  rw [show A * B * (B ^ (g + 1) * Q ^ (g + 1))
      = Q * (A * B ^ g * Q ^ g) from by
    rw [show A * B * (B ^ (g + 1) * Q ^ (g + 1))
        = A * (B * B ^ (g + 1)) * Q ^ (g + 1) from by ring]
    rw [hBmul, pow_succ' Q g]
    ring]
  field_simp

end FormalDerivativeRiemann
