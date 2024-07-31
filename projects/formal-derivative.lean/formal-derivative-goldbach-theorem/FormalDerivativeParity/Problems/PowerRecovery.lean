import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# 局部重数整除与全局幂恢复

对正整数 `n`，若每个素因子的重数 `v_p(n)` 都被 `k` 整除，则 `n` 是 `k` 次幂：
逐坐标除以 `k` 重组成整数根。这是正整数上“局部信息拼回整体”的完整形式。

数域一侧的障碍分两步，本模块给出其初等核心：
`ℤ[√−5]` 中 `x² + 5y² = 2` 无整数解（模 `5` 二次剩余），
即 `(2) = 𝔭²` 的候选根理想 `𝔭` 不是主理想。
完整的理想类论证（先造候选根理想 `J`，再问 `J` 是否主、单位是否为 `k` 次幂）
需要数域理想算术，本包未引入，此处只锁定单位/范数障碍。
-/

namespace FormalDerivativeParity

/-- **正向恢复**：所有局部重数被 `k` 整除，则 `n` 是 `k` 次幂。
候选根逐坐标构造：`m = ∏ p ^ (v_p(n) / k)`。 -/
theorem exists_pow_of_dvd_valuations {n k : ℕ} (hk : 0 < k) (hn : n ≠ 0)
    (h : ∀ p, k ∣ n.factorization p) : ∃ m, n = m ^ k := by
  classical
  set m := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / k) with hm
  refine ⟨m, ?_⟩
  rw [hm, ← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hn).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  rw [← pow_mul, Nat.div_mul_cancel (h p)]

/-- **反向**：`k` 次幂的每个局部重数都被 `k` 整除。 -/
theorem dvd_valuations_of_pow {n k m : ℕ} (h : n = m ^ k) (hn : n ≠ 0) (p : ℕ) :
    k ∣ n.factorization p := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [h, pow_zero, Nat.factorization_one]
    exact Nat.dvd_zero 0
  · rw [h, Nat.factorization_pow m k, Finsupp.nsmul_apply]
    exact ⟨m.factorization p, Nat.nsmul_eq_mul _ _⟩

/-- **恢复判据（正整数）**：`k ∣ v_p(n)` 处处成立当且仅当 `n` 是 `k` 次幂。
在 `ℤ` 上两步障碍（候选根存在、单位开根）都不出现。 -/
theorem isPow_iff_dvd_valuations {n k : ℕ} (hk : 0 < k) (hn : n ≠ 0) :
    (∃ m, n = m ^ k) ↔ ∀ p, k ∣ n.factorization p := by
  constructor
  · rintro ⟨m, rfl⟩
    exact fun p => dvd_valuations_of_pow rfl hn p
  · exact exists_pow_of_dvd_valuations hk hn

section NormObstruction

/-- `2` 不是 `ℤ[√−5]` 中的范数：`x² + 5 y² = 2` 无整数解
（模 `5`：`x² ≡ 2`，而 `2` 非 `𝔽₅` 平方）。
这正是 `𝔭 = (2, 1+√−5)` 非主理想的初等核心：若 `𝔭 = (α)`，
则 `N(α)² = N(𝔭)² = N(2) = 4` 迫使 `N(α) = ±2`，无解。 -/
theorem no_norm_two : ∀ x y : ℤ, x ^ 2 + 5 * y ^ 2 ≠ 2 := by
  intro x y h
  have h5 := congrArg (Int.castRingHom (ZMod 5)) h
  simp only [map_add, map_mul, map_pow, map_ofNat] at h5
  have hzero : (5 : ZMod 5) = 0 := by decide
  rw [hzero, zero_mul, add_zero] at h5
  have hsq : ∀ z : ZMod 5, z ^ 2 ≠ 2 := by decide
  exact hsq _ h5

/-- `2` 在 `ℤ` 中不是平方（范数障碍在 `ℤ` 上不出现，在 `ℤ[√−5]` 中出现）。 -/
theorem two_not_square_int : ¬ ∃ x : ℤ, x ^ 2 = 2 := by
  rintro ⟨x, hx⟩
  have h := no_norm_two x 0
  simp at h
  exact h hx

end NormObstruction

end FormalDerivativeParity
