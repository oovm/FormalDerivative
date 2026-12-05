import FormalDerivativeRiemann.KummerCubicIrreducibleAQ
import FormalDerivativeRiemann.KummerSplitLeadGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 任意首一 `D` 的 Euler 系数消失（逻辑块 S7a）

把 S2 的分裂假设替换为**纯代数条件** `φ^d = φ`（逐点），从而对任意首一 `D`
（不要求分裂）证明 `A_n = 0 (n ≥ d)`：

* `scaleLT`：`degreeLT k d` 上乘以 `c ∈ kˣ` 是双射；
* `resultant_C_mul_eq`：`Res(D, c·r) = c^{deg D}·Res(D, r)`；
* `sum_degreeLT_resultant_eq_zero_of_pow`：外层结式和
  `Σ_{deg r < d} φ(Res(D,r)) = 0`（缩放轨道 + 特征正交性）；
* `AQ_eq_zero_of_monic_of_mod`：`D` 首一 `deg D = d ≡ 1 (mod 3)`、`φ³ = 1`
  非平凡 ⇒ `A_n = 0 (n ≥ d)`。

这把 S2（分裂 `D`）与 S5d-1（不可约三次）统一并推广到任意次数
`d ≡ 1 (mod 3)`；配合 S6f 的 zeta 闭式，**任意**（分裂或不可约）四次
`D` 的仿射 L 因子次数 ≤ 3 不再需要分裂假设。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset MulChar
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## `degreeLT` 的乘性缩放 -/

/-- 乘以 `c ∈ kˣ` 是 `degreeLT k d` 上的双射。 -/
noncomputable def scaleLT (c : kˣ) (d : ℕ) :
    Polynomial.degreeLT k d ≃ Polynomial.degreeLT k d where
  toFun r := ⟨Polynomial.C (c : k) * r.1, Polynomial.mem_degreeLT.mpr (by
    rw [Polynomial.degree_C_mul (Units.ne_zero c)]
    exact Polynomial.mem_degreeLT.mp r.2)⟩
  invFun r := ⟨Polynomial.C ((c⁻¹ : kˣ) : k) * r.1, Polynomial.mem_degreeLT.mpr (by
    rw [Polynomial.degree_C_mul (Units.ne_zero c⁻¹)]
    exact Polynomial.mem_degreeLT.mp r.2)⟩
  left_inv r := by
    refine Subtype.ext ?_
    have h1 : ((c⁻¹ : kˣ) : k) * (c : k) = 1 := Units.inv_mul c
    show Polynomial.C ((c⁻¹ : kˣ) : k) * (Polynomial.C (c : k) * r.1) = r.1
    rw [← mul_assoc, ← Polynomial.C_mul, h1, Polynomial.C_1, one_mul]
  right_inv r := by
    refine Subtype.ext ?_
    have h1 : (c : k) * ((c⁻¹ : kˣ) : k) = 1 := Units.mul_inv c
    show Polynomial.C (c : k) * (Polynomial.C ((c⁻¹ : kˣ) : k) * r.1) = r.1
    rw [← mul_assoc, ← Polynomial.C_mul, h1, Polynomial.C_1, one_mul]

/-! ## 结式的齐次性 -/

/-- `Res(D, c·r) = c^{deg D}·Res(D, r)`（`c ≠ 0`）。 -/
theorem resultant_C_mul_eq (D : k[X]) (hD : D.Monic) {c : k} (hc : c ≠ 0) (r : k[X]) :
    Polynomial.resultant D (Polynomial.C c * r)
      = c ^ D.natDegree * Polynomial.resultant D r := by
  have h := Polynomial.resultant_mul_right (f := D) (g₁ := Polynomial.C c)
    (g₂ := r) (m := D.natDegree) le_rfl
  rw [Polynomial.natDegree_C, zero_add] at h
  have hdeg : (Polynomial.C c * r).natDegree = r.natDegree :=
    Polynomial.natDegree_C_mul (p := r) hc
  have hLHS : Polynomial.resultant D (Polynomial.C c * r) D.natDegree
      ((Polynomial.C c * r).natDegree)
      = Polynomial.resultant D (Polynomial.C c * r) := by
    rw [show Polynomial.resultant D (Polynomial.C c * r)
        = Polynomial.resultant D (Polynomial.C c * r) D.natDegree
            (Polynomial.C c * r).natDegree from rfl, hdeg]
  have hR : Polynomial.resultant D (Polynomial.C c) D.natDegree 0 = c ^ D.natDegree := by
    rw [Polynomial.resultant_C_right, Polynomial.Monic.coeff_natDegree hD,
      one_pow, one_mul]
  have hR2 : Polynomial.resultant D r D.natDegree r.natDegree
      = Polynomial.resultant D r := by
    rw [show Polynomial.resultant D r
        = Polynomial.resultant D r D.natDegree r.natDegree from rfl]
  rw [hLHS, hdeg, h, hR, hR2]

/-! ## 外层结式和为零 -/

/-- **外层结式和为零**：`φ^d ≠ 1` 时
`Σ_{deg r < d} φ(Res(D,r)) = 0`。 -/
theorem sum_degreeLT_resultant_eq_zero_of_pow_ne_one {φ : MulChar kˣ ℂ}
    {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d)
    (hφd : φ ^ d ≠ 1) :
    (∑ r : Polynomial.degreeLT k d, kummerChar φ (Polynomial.resultant D r.1)) = 0 := by
  classical
  set S : ℂ := ∑ r : Polynomial.degreeLT k d,
    kummerChar φ (Polynomial.resultant D r.1) with hS
  -- 每个 `c` 的内层和都等于 `S`
  have hstep : ∀ c : kˣ,
      (∑ r : Polynomial.degreeLT k d,
        kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1))) = S := by
    intro c
    refine Fintype.sum_equiv (scaleLT c d) _ _ (fun r => ?_)
    rfl
  -- 齐次性
  have hhom : ∀ (c : kˣ) (r : Polynomial.degreeLT k d),
      kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1))
        = kummerChar φ ((c : k) ^ d) * kummerChar φ (Polynomial.resultant D r.1) := by
    intro c r
    rw [resultant_C_mul_eq D hD (Units.ne_zero c) r.1, hdeg, map_mul]
  -- 常数和：`Σ_c Σ_r = card·S`
  have hconstSum : (∑ c : kˣ, ∑ r : Polynomial.degreeLT k d,
        kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1)))
      = (Fintype.card kˣ : ℂ) * S := by
    rw [Finset.sum_congr rfl (fun c _ => hstep c), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  -- 双侧和
  have hdouble : (∑ c : kˣ, ∑ r : Polynomial.degreeLT k d,
        kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1)))
      = (∑ c : kˣ, kummerChar φ ((c : k) ^ d)) * S := by
    calc (∑ c : kˣ, ∑ r : Polynomial.degreeLT k d,
          kummerChar φ (Polynomial.resultant D (Polynomial.C (c : k) * r.1)))
        = ∑ c : kˣ, (kummerChar φ ((c : k) ^ d) * S) := by
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [hS, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun r _ => hhom c r)
      _ = (∑ c : kˣ, kummerChar φ ((c : k) ^ d)) * S := (Finset.sum_mul _ _ _).symm
  -- 对 `c` 的特征和为零
  have hzero : (∑ c : kˣ, kummerChar φ ((c : k) ^ d)) = 0 := by
    have hterm : ∀ c : kˣ, kummerChar φ ((c : k) ^ d) = (φ ^ d) c := by
      intro c
      rw [map_pow, kummerChar_apply_unit]
      rw [MulChar.pow_apply' φ (by
        intro hd0
        exact hφd (by rw [hd0, pow_zero])) c]
    rw [Finset.sum_congr rfl (fun c _ => hterm c), MulChar.sum_eq_zero_of_ne_one hφd]
  -- 合并：`(q−1)·S = 0`
  have hcard : (Fintype.card kˣ : ℂ) * S = 0 := by
    rw [← hconstSum, hdouble, hzero, zero_mul]
  have hq1 : (Fintype.card kˣ : ℂ) ≠ 0 := by
    rw [Fintype.card_units]
    have hq : 1 < Fintype.card k := Fintype.one_lt_card
    have hpos : Fintype.card k - 1 ≠ 0 := by omega
    exact_mod_cast hpos
  exact (mul_eq_zero.mp hcard).resolve_left hq1

/-! ## `AQ` 的消失 -/

/-- **任意首一 `D` 的 Euler 系数消失**：`D` 首一、`deg D = d`、
`φ^d ≠ 1`，则 `A_n = 0`（`n ≥ d`）。 -/
theorem AQ_eq_zero_of_monic_of_pow_ne_one {φ : MulChar kˣ ℂ} {d : ℕ} (hφd : φ ^ d ≠ 1)
    {D : k[X]} (hD : D.Monic) (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    {n : ℕ} (hn : d ≤ n) :
    AQ (kummerRes φ D) n = 0 := by
  classical
  -- 把 `kummerRes` 的结式换成 `Res(D, f)`，保留与 `f` 无关的交换符号。
  have hAQ' : AQ (kummerRes φ D) n
      = kummerChar φ ((-1 : k) ^ (n * d))
        * ∑ f ∈ monicFinsetQ (k := k) n,
            kummerChar φ (Polynomial.resultant D f) := by
    rw [AQ, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun f hf => ?_)
    obtain ⟨hfm, hfd⟩ := mem_monicFinsetQ.mp hf
    have hres : Polynomial.resultant f D
        = (-1 : k) ^ (n * d) * Polynomial.resultant D f := by
      have h1 : Polynomial.resultant f D = Polynomial.resultant f D n d := by
        rw [show Polynomial.resultant f D
            = Polynomial.resultant f D f.natDegree D.natDegree from rfl, hfd, hdeg]
      have h2 : Polynomial.resultant D f d n = Polynomial.resultant D f := by
        rw [show Polynomial.resultant D f
            = Polynomial.resultant D f D.natDegree f.natDegree from rfl, hdeg, hfd]
      rw [h1, Polynomial.resultant_comm f D n d, h2]
    calc kummerRes φ D f
        = kummerChar φ (Polynomial.resultant f D) := rfl
      _ = kummerChar φ ((-1 : k) ^ (n * d) * Polynomial.resultant D f) := by rw [hres]
      _ = kummerChar φ ((-1 : k) ^ (n * d)) * kummerChar φ (Polynomial.resultant D f) :=
            map_mul _ _ _
  rw [hAQ', sum_monicFinsetQ n]
  -- 参数化：`f = r + D·h`
  have hchange : (∑ f : {f : k[X] // f.Monic ∧ f.natDegree = n},
        kummerChar φ (Polynomial.resultant D f.1))
      = ∑ q : Polynomial.degreeLT k d × {h : k[X] // h.Monic ∧ h.natDegree = n - d},
          kummerChar φ (Polynomial.resultant D (q.1.1 + D * q.2.1)) := by
    have h := Fintype.sum_equiv (monicParamEquiv hD hdeg hd1 hn).symm
      (fun q : Polynomial.degreeLT k d × {h : k[X] // h.Monic ∧ h.natDegree = n - d} =>
        kummerChar φ (Polynomial.resultant D (q.1.1 + D * q.2.1)))
      (fun f : {f : k[X] // f.Monic ∧ f.natDegree = n} =>
        kummerChar φ (Polynomial.resultant D f.1)) (fun q => rfl)
    exact h.symm
  have hinner : ∀ r : Polynomial.degreeLT k d,
      (∑ h : {h : k[X] // h.Monic ∧ h.natDegree = n - d},
        kummerChar φ (Polynomial.resultant D (r.1 + D * h.1)))
      = (Fintype.card k ^ (n - d)) * kummerChar φ (Polynomial.resultant D r.1) := by
    intro r
    have hr : r.1.natDegree < d := by
      rcases eq_or_ne r.1 0 with h0 | h0
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr
          (Polynomial.mem_degreeLT.mp r.2)
    have hconst : ∀ h : {h : k[X] // h.Monic ∧ h.natDegree = n - d},
        kummerChar φ (Polynomial.resultant D (r.1 + D * h.1))
          = kummerChar φ (Polynomial.resultant D r.1) := by
      intro h
      rw [resultant_add_mul_of_monic hD hdeg hr h.2.1.ne_zero]
    rw [Finset.sum_congr rfl (fun h _ => hconst h)]
    simp only [Finset.sum_const, Finset.card_univ, card_monic_natDegree, nsmul_eq_mul,
      Nat.cast_pow]
  rw [hchange, Fintype.sum_prod_type, Finset.sum_congr rfl (fun r _ => hinner r),
    ← Finset.mul_sum, sum_degreeLT_resultant_eq_zero_of_pow_ne_one hD hdeg hφd,
    mul_zero, mul_zero]

/-- 三次同余情形：`d ≡ 1 (mod 3)` 时 `φ^d = φ`，故 `φ^d ≠ 1`。 -/
theorem AQ_eq_zero_of_monic_of_mod {φ : MulChar kˣ ℂ} (hφ1 : φ ≠ 1) (hφ3 : φ ^ 3 = 1)
    {D : k[X]} (hD : D.Monic) {d : ℕ} (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    (hdmod : d % 3 = 1) {n : ℕ} (hn : d ≤ n) :
    AQ (kummerRes φ D) n = 0 := by
  have hφd : φ ^ d ≠ 1 := by
    have hd' : d = 3 * (d / 3) + 1 := by omega
    have hφeq : φ ^ d = φ := by
      rw [hd', pow_add, pow_mul, hφ3, one_pow, one_mul, pow_one]
    intro h
    exact hφ1 (hφeq.symm.trans h)
  exact AQ_eq_zero_of_monic_of_pow_ne_one hφd hD hdeg hd1 hn

/-- **一般互素阶的 Euler 系数消失**：`φ^m = 1`、`φ ≠ 1`、
`Nat.Coprime m d` 且 `D` 首一 `deg D = d` 时，`A_n = 0`（`n ≥ d`）。 -/
theorem AQ_eq_zero_of_monic_of_coprime {φ : MulChar kˣ ℂ} {m d : ℕ}
    (hφm : φ ^ m = 1) (hφ1 : φ ≠ 1) (hco : Nat.Coprime m d)
    {D : k[X]} (hD : D.Monic) (hdeg : D.natDegree = d) (hd1 : 1 ≤ d)
    {n : ℕ} (hn : d ≤ n) :
    AQ (kummerRes φ D) n = 0 :=
  AQ_eq_zero_of_monic_of_pow_ne_one (pow_ne_one_of_coprime φ hφ1 hφm hco)
    hD hdeg hd1 hn

end Kummer
end FormalDerivativeRiemann
