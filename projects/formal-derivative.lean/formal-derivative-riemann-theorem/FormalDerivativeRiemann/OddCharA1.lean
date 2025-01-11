import FormalDerivativeRiemann.OddCharA2

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 一次系数 `A_1 = S_q`

对任意有限域 `k`，三点特征 `χ(P) = η(-1)^{deg P} ∏_{t∈{0,1,2}} η(P(t))` 的一次项

`A_1 = Σ_{c ∈ k} χ(X + c)`

满足 `χ(X + c) = η(-1)η(c)η(1+c)η(2+c) = η(M(-c))`，其中 `M = X(X-1)(X-2)`
（三个符号 `(-1)³ = -1` 与前面的 `η(-1)` 抵消）。换元 `a = -c` 并用
`sum_M_eq_Sq` 即得 `A_1 = S_q(k)`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial MulChar
open scoped BigOperators

section A1

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
/-- `monicOfG 1 a` 在任意点的取值。 -/
theorem eval_monicOfG_one (c t : k) :
    (monicOfG 1 (fun _ : Fin 1 => c)).eval t = t + c := by
  simp [monicOfG]

/-- 一次首一多项式的三点特征。 -/
theorem chiQC_monicOfG_one (c : k) :
    chiQC k (monicOfG 1 (fun _ : Fin 1 => c))
      = etaC k (-1) * (etaC k c * etaC k (1 + c) * etaC k (2 + c)) := by
  unfold chiQC chiQ
  rw [natDegree_monicOfG, pow_one, eval_monicOfG_one, eval_monicOfG_one, eval_monicOfG_one]
  push_cast
  simp only [etaC_apply, zero_add]

/-- **`A_1 = S_q`**：首一一次多项式的三点特征和等于点数误差。 -/
theorem AQ_one : AQ (chiQC k) 1 = (Sq k : ℂ) := by
  classical
  -- 展开成 `k` 上的求和
  have hexp : AQ (chiQC k) 1
      = ∑ c : k, etaC k (-1) * (etaC k c * etaC k (1 + c) * etaC k (2 + c)) := by
    rw [AQ, monicFinsetQ, Finset.sum_image (fun a _ b _ h => monicOfG_injective 1 h)]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) k)
      (fun a : Fin 1 → k => chiQC k (monicOfG 1 a))
      (fun c : k => chiQC k (monicOfG 1 (fun _ => c))) ?_]
    · exact Finset.sum_congr rfl fun c _ => chiQC_monicOfG_one c
    · intro a
      have h : a = fun _ => a 0 := by funext i; fin_cases i; rfl
      rw [h]
      simp
  -- 每项等于 `η(M(-c))`
  have hterm : ∀ c : k, etaC k (-1) * (etaC k c * etaC k (1 + c) * etaC k (2 + c))
      = etaC k ((-c) * ((-c) - 1) * ((-c) - 2)) := by
    intro c
    rw [show (-c) * ((-c) - 1) * ((-c) - 2) = (-1) * (c * (1 + c) * (2 + c)) by ring,
      map_mul, map_mul, map_mul]
  rw [hexp, Finset.sum_congr rfl fun c _ => hterm c]
  -- 换元 `a = -c`，接上 `Sq k`
  rw [Fintype.sum_equiv (Equiv.neg k)
    (fun c : k => etaC k ((-c) * ((-c) - 1) * ((-c) - 2)))
    (fun a : k => etaC k (a * (a - 1) * (a - 2))) (fun c => rfl)]
  have h : ((∑ x : k, quadraticChar k (x * (x - 1) * (x - 2)) : ℤ) : ℂ) = ((Sq k : ℤ) : ℂ) := by
    rw [sum_M_eq_Sq k]
  rwa [Int.cast_sum] at h

end A1

/-- 回归：`𝔽₅` 上 `A_1 = S_5 = 2`。 -/
theorem AQ_one_five : AQ (chiQC (ZMod 5)) 1 = 2 := by
  rw [AQ_one, Sq_five]
  norm_num
