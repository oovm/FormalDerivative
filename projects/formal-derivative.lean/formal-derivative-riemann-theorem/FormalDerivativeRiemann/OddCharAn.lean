import FormalDerivativeRiemann.OddCharA1
import FormalDerivativeRiemann.CubicModulusGeneral

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 高阶系数 `A_n = 0`（`n ≥ 3`）

三点特征 `χ(f) = η(-1)^{deg f} ∏_{t∈{0,1,2}} η(f(t))` 只依赖 `f` 除以
`M = X(X-1)(X-2)` 的余式（以及次数奇偶）。用 `monicDegMG M n b p = M·g + r`
参数化首一 `n` 次多项式（`n ≥ 3`），每个残类 `p` 恰有 `q^{n-3}` 个多项式，于是

`A_n = q^{n-3} · η(-1)^n · Σ_p η(p₀)η(p₀+p₁+p₂)η(p₀+2p₁+4p₂)`。

最后一个和为零：换元 `(p₀,p₁,p₂) ↦ (u,v,c) = (p₀, p₀+p₁+p₂, p₂)` 后，第三值是
`2v - u + 2c`；固定 `(u,v)` 对 `c` 求和是平移加伸缩，恰为 `Σ η = 0`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial MulChar
open scoped BigOperators

section An

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-! ## 三次模 `M = X(X-1)(X-2)` -/

/-- 三次模 `M = X(X-1)(X-2)`。 -/
noncomputable def MMod (k : Type*) [Field k] : k[X] := X * (X - C 1) * (X - C 2)

theorem monic_MMod : (MMod k).Monic := by
  unfold MMod
  exact (monic_X.mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2)

theorem natDegree_MMod : (MMod k).natDegree = 3 := by
  unfold MMod
  rw [Monic.natDegree_mul (monic_X.mul (monic_X_sub_C 1)) (monic_X_sub_C 2),
    Monic.natDegree_mul monic_X (monic_X_sub_C 1), natDegree_X, natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem eval_MMod_zero : (MMod k).eval 0 = 0 := by simp [MMod]

theorem eval_MMod_one : (MMod k).eval 1 = 0 := by simp [MMod]

theorem eval_MMod_two : (MMod k).eval 2 = 0 := by simp [MMod]

/-! ## 低阶部分的三点取值 -/

omit [Fintype k] [DecidableEq k] in
theorem eval_lowPartG_zero (p : Fin 3 → k) : (lowPartG p).eval 0 = p 0 := by
  simp [lowPartG]

omit [Fintype k] [DecidableEq k] in
theorem eval_lowPartG_one (p : Fin 3 → k) : (lowPartG p).eval 1 = p 0 + p 1 + p 2 := by
  simp [lowPartG]

omit [Fintype k] [DecidableEq k] in
theorem eval_lowPartG_two (p : Fin 3 → k) :
    (lowPartG p).eval 2 = p 0 + 2 * p 1 + 4 * p 2 := by
  simp [lowPartG]
  ring

/-! ## 残类和为零 -/

/-- 三次残类上的特征和为零。 -/
theorem sum_eta_three_coords (hk : ringChar k ≠ 2) :
    (∑ p : Fin 3 → k, etaC k (p 0) * etaC k (p 0 + p 1 + p 2)
      * etaC k (p 0 + 2 * p 1 + 4 * p 2)) = 0 := by
  classical
  have hsum0 : (∑ v : k, etaC k v) = 0 := by
    have h := quadraticChar_sum_zero (F := k) hk
    have h' : ((∑ v : k, quadraticChar k v : ℤ) : ℂ) = 0 := by rw [h]; norm_num
    rwa [Int.cast_sum] at h'
  -- 换元 `(p₀,p₁,p₂) ↦ (u,v,c) = (p₀, p₀+p₁+p₂, p₂)`
  have hbij : (∑ p : Fin 3 → k, etaC k (p 0) * etaC k (p 0 + p 1 + p 2)
        * etaC k (p 0 + 2 * p 1 + 4 * p 2))
      = ∑ q : (k × k) × k, etaC k q.1.1 * etaC k q.1.2
          * etaC k (2 * q.1.2 - q.1.1 + 2 * q.2) := by
    let e : (Fin 3 → k) ≃ ((k × k) × k) :=
      { toFun := fun p => ((p 0, p 0 + p 1 + p 2), p 2)
        invFun := fun q => ![(q.1).1, (q.1).2 - (q.1).1 - q.2, q.2]
        left_inv := by
          intro p
          funext i
          fin_cases i <;> simp <;> ring
        right_inv := by
          intro q
          obtain ⟨⟨a, b⟩, c⟩ := q
          ext <;> simp <;> ring }
    refine Fintype.sum_equiv (M := ℂ) e
      (fun p : Fin 3 → k => etaC k (p 0) * etaC k (p 0 + p 1 + p 2)
        * etaC k (p 0 + 2 * p 1 + 4 * p 2))
      (fun q : (k × k) × k => etaC k q.1.1 * etaC k q.1.2
        * etaC k (2 * q.1.2 - q.1.1 + 2 * q.2)) ?_
    intro p
    show etaC k (p 0) * etaC k (p 0 + p 1 + p 2) * etaC k (p 0 + 2 * p 1 + 4 * p 2)
      = etaC k (p 0) * etaC k (p 0 + p 1 + p 2)
        * etaC k (2 * (p 0 + p 1 + p 2) - p 0 + 2 * p 2)
    rw [show 2 * (p 0 + p 1 + p 2) - p 0 + 2 * p 2 = p 0 + 2 * p 1 + 4 * p 2 by ring]
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- 固定 `(u,v)` 后对 `c` 求和为零
  have hinner : ∀ u v : k, (∑ c : k, etaC k u * etaC k v * etaC k (2 * v - u + 2 * c)) = 0 := by
    intro u v
    rw [← Finset.mul_sum]
    have hzero : (∑ c : k, etaC k (2 * v - u + 2 * c)) = 0 := by
      have h1 : (∑ c : k, etaC k ((2 * v - u) + 2 * c))
          = ∑ c : k, etaC k ((2 * v - u) + c) :=
        Equiv.sum_comp (Equiv.mulLeft₀ 2 (Ring.two_ne_zero hk))
          (fun w : k => etaC k ((2 * v - u) + w))
      have h2 : (∑ c : k, etaC k ((2 * v - u) + c)) = ∑ w : k, etaC k w :=
        Equiv.sum_comp (Equiv.addLeft (2 * v - u)) (fun w : k => etaC k w)
      rw [h1, h2, hsum0]
    rw [hzero, mul_zero]
  simp_rw [hinner]
  simp

/-! ## 高阶项归零 -/

/-- 首一 `n` 次多项式与 `(Fin (n-3) → k) × (Fin 3 → k)` 的双射求和。 -/
theorem sum_monicFinsetQ_eq (n : ℕ) (hn : 3 ≤ n) :
    (∑ f ∈ monicFinsetQ (k := k) n, chiQC k f)
      = ∑ x : (Fin (n - 3) → k) × (Fin 3 → k), chiQC k (monicDegMG (MMod k) n x.1 x.2) := by
  classical
  have hM : (MMod k).Monic := monic_MMod
  have hdeg : (MMod k).natDegree = 3 := natDegree_MMod
  have hset : monicFinsetQ (k := k) n
      = Finset.univ.image (fun x : (Fin (n - 3) → k) × (Fin 3 → k) =>
          monicDegMG (MMod k) n x.1 x.2) := by
    ext f
    rw [mem_monicFinsetQ, Finset.mem_image]
    constructor
    · rintro ⟨hm, hd⟩
      obtain ⟨x, hx⟩ := monicDegMG_surjective hM hdeg n hn f hm hd
      exact ⟨x, Finset.mem_univ _, hx.symm⟩
    · rintro ⟨x, -, rfl⟩
      exact ⟨monic_monicDegMG hM hdeg n hn x.1 x.2, natDegree_monicDegMG hM hdeg n hn x.1 x.2⟩
  rw [hset, Finset.sum_image (fun x _ y _ h => monicDegMG_injective hM hdeg n hn h)]

/-- **`A_n = 0`**（`n ≥ 3`）。 -/
theorem AQ_eq_zero (hk : ringChar k ≠ 2) (n : ℕ) (hn : 3 ≤ n) : AQ (chiQC k) n = 0 := by
  classical
  have hM : (MMod k).Monic := monic_MMod
  have hdeg : (MMod k).natDegree = 3 := natDegree_MMod
  rw [AQ, sum_monicFinsetQ_eq n hn]
  -- 每项只依赖残类
  have hpt : ∀ x : (Fin (n - 3) → k) × (Fin 3 → k),
      chiQC k (monicDegMG (MMod k) n x.1 x.2)
        = etaC k (-1) ^ n * (etaC k ((lowPartG x.2).eval 0)
            * etaC k ((lowPartG x.2).eval 1) * etaC k ((lowPartG x.2).eval 2)) := by
    intro x
    have hev0 : (monicDegMG (MMod k) n x.1 x.2).eval 0 = (lowPartG x.2).eval 0 := by
      unfold monicDegMG highPartMG
      rw [eval_add, eval_mul, eval_MMod_zero, zero_mul, zero_add]
    have hev1 : (monicDegMG (MMod k) n x.1 x.2).eval 1 = (lowPartG x.2).eval 1 := by
      unfold monicDegMG highPartMG
      rw [eval_add, eval_mul, eval_MMod_one, zero_mul, zero_add]
    have hev2 : (monicDegMG (MMod k) n x.1 x.2).eval 2 = (lowPartG x.2).eval 2 := by
      unfold monicDegMG highPartMG
      rw [eval_add, eval_mul, eval_MMod_two, zero_mul, zero_add]
    unfold chiQC chiQ
    rw [natDegree_monicDegMG hM hdeg n hn, hev0, hev1, hev2]
    push_cast
    simp only [etaC_apply]
  rw [Finset.sum_congr rfl fun x _ => hpt x, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun b _ => ?_
  simp_rw [eval_lowPartG_zero, eval_lowPartG_one, eval_lowPartG_two]
  rw [← Finset.mul_sum, sum_eta_three_coords hk, mul_zero]

end An
