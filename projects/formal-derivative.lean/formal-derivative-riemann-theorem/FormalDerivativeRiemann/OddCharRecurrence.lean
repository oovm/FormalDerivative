import FormalDerivativeRiemann.OddCharAn

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# 二阶递推与精确公式

L 多项式已在任意奇特征有限域上确定为 `L(u) = 1 + S_q u + q u²`
（`AQ_zero`、`AQ_one`、`AQ_two`、`AQ_eq_zero`）。代入有限双计数
`n·A_n = Σ_{j≤n} B_j A_{n-j}`（`double_countingQ`）得系数序列的初值与二阶递推：

* `BQ_one`：`B_1 = S_q`；
* `BQ_two`：`B_2 = 2q - S_q²`；
* `BQ_recurrence`：`B_{n+2} = -S_q B_{n+1} - q B_n`（`n ≥ 1`）。

配合 `Sq_eq_BQ`（`E_j = B_j`），素幂点数误差满足同一递推；`BQ_closed_form`
给出闭式 `E_j = -(ρ^j + ρ'^j)`，其中 `ρ, ρ'` 是 `X² + S_q X + q` 的两根。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial MulChar
open scoped BigOperators

section Recurrence

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

omit [Fintype k] [DecidableEq k] in
theorem monic_eq_one_of_natDegree_zero_k {f : k[X]} (hm : f.Monic) (hd : f.natDegree = 0) :
    f = 1 := by
  have h := eq_C_of_natDegree_eq_zero hd
  have hc : f.coeff 0 = 1 := by
    have := hm
    rw [Monic, leadingCoeff, hd] at this
    exact this
  rw [h, hc, map_one]

theorem AQ_zero : AQ (chiQC k) 0 = 1 := by
  classical
  rw [AQ]
  have h : monicFinsetQ (k := k) 0 = {1} := by
    ext f
    rw [mem_monicFinsetQ, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hd⟩
      exact monic_eq_one_of_natDegree_zero_k hm hd
    · rintro rfl
      exact ⟨monic_one, natDegree_one⟩
  rw [h, Finset.sum_singleton, chiQC_one]

theorem BQ_one (hk : ringChar k ≠ 2) : BQ (chiQC k) 1 = ((Sq k : ℤ) : ℂ) := by
  have h := double_countingQ (chiQC_one (k := k)) (chiQC_mul (k := k)) 1 le_rfl
  rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, AQ_zero, AQ_one] at h
  simp only [Nat.cast_one, one_mul, mul_one] at h
  exact h.symm

theorem BQ_two (hk : ringChar k ≠ 2) :
    BQ (chiQC k) 2 = 2 * (Fintype.card k : ℂ) - ((Sq k : ℤ) : ℂ) ^ 2 := by
  have h := double_countingQ (chiQC_one (k := k)) (chiQC_mul (k := k)) 2 (by norm_num)
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hI, Finset.sum_insert (by decide), Finset.sum_singleton,
    show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl] at h
  rw [AQ_two hk, AQ_one, AQ_zero, BQ_one hk, mul_one] at h
  linear_combination -h

/-- **二阶递推**：`B_{n+2} = -S_q B_{n+1} - q B_n`。 -/
theorem BQ_recurrence (hk : ringChar k ≠ 2) (n : ℕ) (hn : 1 ≤ n) :
    BQ (chiQC k) (n + 2)
      = -((Sq k : ℤ) : ℂ) * BQ (chiQC k) (n + 1)
        - (Fintype.card k : ℂ) * BQ (chiQC k) n := by
  have h := double_countingQ (chiQC_one (k := k)) (chiQC_mul (k := k)) (n + 2) (by omega)
  have hsub : ({n, n + 1, n + 2} : Finset ℕ) ⊆ Finset.Icc 1 (n + 2) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    rcases hj with rfl | rfl | rfl <;> omega
  have hzero : ∀ j ∈ Finset.Icc 1 (n + 2), j ∉ ({n, n + 1, n + 2} : Finset ℕ) →
      BQ (chiQC k) j * AQ (chiQC k) (n + 2 - j) = 0 := by
    intro j hj hjn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjn
    have hj2 : j ≤ n + 2 := (Finset.mem_Icc.mp hj).2
    have hge : 3 ≤ n + 2 - j := by
      rcases Nat.lt_or_ge j (n + 2) with hlt | hge
      · have h1 : j ≠ n := fun hh => hjn (Or.inl hh)
        have h2 : j ≠ n + 1 := fun hh => hjn (Or.inr (Or.inl hh))
        omega
      · have h3 : j = n + 2 := by omega
        exact absurd h3 (fun hh => hjn (Or.inr (Or.inr hh)))
    rw [AQ_eq_zero hk (n + 2 - j) hge, mul_zero]
  have h3 : (∑ j ∈ ({n, n + 1, n + 2} : Finset ℕ),
        BQ (chiQC k) j * AQ (chiQC k) (n + 2 - j))
      = BQ (chiQC k) n * (Fintype.card k : ℂ)
        + BQ (chiQC k) (n + 1) * ((Sq k : ℤ) : ℂ) + BQ (chiQC k) (n + 2) := by
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega),
      Finset.sum_singleton,
      show n + 2 - n = 2 from by omega, show n + 2 - (n + 1) = 1 from by omega,
      show n + 2 - (n + 2) = 0 from by omega,
      AQ_two hk, AQ_one, AQ_zero, mul_one]
    ring
  rw [← Finset.sum_subset hsub hzero, h3, AQ_eq_zero hk (n + 2) (by omega),
    mul_zero] at h
  linear_combination -h

/-- **闭式**：`B_j = -(ρ^j + ρ'^j)`，`ρ, ρ'` 是 `X² + S_q X + q` 的两根。 -/
theorem BQ_closed_form (hk : ringChar k ≠ 2) {ρ : ℂ}
    (hρ : ρ ^ 2 + ((Sq k : ℤ) : ℂ) * ρ + (Fintype.card k : ℂ) = 0) :
    ∀ j : ℕ, 1 ≤ j → BQ (chiQC k) j
      = -(ρ ^ j + (-((Sq k : ℤ) : ℂ) - ρ) ^ j) := by
  have hρ' : ρ ^ 2 = -((Sq k : ℤ) : ℂ) * ρ - (Fintype.card k : ℂ) := by
    linear_combination hρ
  have hσ' : (-((Sq k : ℤ) : ℂ) - ρ) ^ 2
      = -((Sq k : ℤ) : ℂ) * (-((Sq k : ℤ) : ℂ) - ρ) - (Fintype.card k : ℂ) := by
    linear_combination hρ
  -- `f j = -(ρ^j + σ^j)` 满足同一递推
  have hrec : ∀ n : ℕ, -(ρ ^ (n + 2) + (-((Sq k : ℤ) : ℂ) - ρ) ^ (n + 2))
      = -((Sq k : ℤ) : ℂ) * (-(ρ ^ (n + 1) + (-((Sq k : ℤ) : ℂ) - ρ) ^ (n + 1)))
        - (Fintype.card k : ℂ) * (-(ρ ^ n + (-((Sq k : ℤ) : ℂ) - ρ) ^ n)) := by
    intro n
    have e1 : ρ ^ (n + 2) = ρ ^ n * ρ ^ 2 := by ring
    have e2 : (-((Sq k : ℤ) : ℂ) - ρ) ^ (n + 2)
        = (-((Sq k : ℤ) : ℂ) - ρ) ^ n * (-((Sq k : ℤ) : ℂ) - ρ) ^ 2 := by ring
    have e3 : ρ ^ (n + 1) = ρ ^ n * ρ := by ring
    have e4 : (-((Sq k : ℤ) : ℂ) - ρ) ^ (n + 1)
        = (-((Sq k : ℤ) : ℂ) - ρ) ^ n * (-((Sq k : ℤ) : ℂ) - ρ) := by ring
    rw [e1, e2, e3, e4, hρ', hσ']
    ring
  have h1 : BQ (chiQC k) 1 = -(ρ ^ 1 + (-((Sq k : ℤ) : ℂ) - ρ) ^ 1) := by
    rw [BQ_one hk]
    ring
  have h2 : BQ (chiQC k) 2 = -(ρ ^ 2 + (-((Sq k : ℤ) : ℂ) - ρ) ^ 2) := by
    rw [BQ_two hk]
    linear_combination 2 * hρ
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro hj; omega
  | one => intro _; exact h1
  | more m ih1 ih2 =>
      intro _
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        exact h2
      · have hrec' := BQ_recurrence hk m hm
        calc BQ (chiQC k) (m + 2)
            = -((Sq k : ℤ) : ℂ) * BQ (chiQC k) (m + 1)
                - (Fintype.card k : ℂ) * BQ (chiQC k) m := hrec'
          _ = -((Sq k : ℤ) : ℂ)
                * (-(ρ ^ (m + 1) + (-((Sq k : ℤ) : ℂ) - ρ) ^ (m + 1)))
                - (Fintype.card k : ℂ)
                  * (-(ρ ^ m + (-((Sq k : ℤ) : ℂ) - ρ) ^ m)) := by
              rw [ih2 (by omega), ih1 (by omega)]
          _ = -(ρ ^ (m + 2) + (-((Sq k : ℤ) : ℂ) - ρ) ^ (m + 2)) := (hrec m).symm

end Recurrence

/-- 回归：`𝔽₅` 上 `B_3 = -22`（对应 `E_3 = 103 - 125`）。 -/
theorem BQ_three_five : BQ (chiQC (ZMod 5)) 3 = -22 := by
  have hk : ringChar (ZMod 5) ≠ 2 := by
    have h5 : ringChar (ZMod 5) = 5 :=
      (ringChar.eq_iff (R := ZMod 5) (p := 5)).mpr inferInstance
    rw [h5]; norm_num
  have h := BQ_recurrence (k := ZMod 5) hk 1 le_rfl
  rw [BQ_one hk, BQ_two hk, Sq_five] at h
  norm_num at h ⊢
  exact h
