import FormalDerivativeRiemann.KummerNormWeightGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 右乘单列 Kummer 函数的循环移位与精确权重（逻辑块 S70）

设 `s` 只有第 `j` 列 `B`。若 `(k+j)%m=r`，则第 `r` 列中来自 `u_k` 的项
是唯一可能非零的项：

`(u*s)_r = D^((k+j)/m)u_kB`。

当 `u_k≠0`、`B≠0`、`D≠0` 时，其次数精确，并且

`w_r((u*s)_r)=w_k(u_k)+j·d+m·deg B`。

不同输入列移到不同输出列。该接口用于后续辅助函数 `W≠0` 的最高权重项
支配，不需要展开一般结式或证明一般范数乘法性。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- 固定 `k,j` 且 `(k+j)%m=r` 时，卷积第 `r` 列恰为对应单项。 -/
theorem mulMColumn_single_eq_of_mod_eq {m : ℕ} (hm : 0 < m) (D : F[X])
    (u : Fin m → F[X]) {j k r : Fin m} (B : F[X])
    (hk : (k.val + j.val) % m = r.val) :
    mulMColumn m D u (cfuncMSingle (D := D) j B).A r
      = D ^ ((k.val + j.val) / m) * u k * B := by
  classical
  unfold mulMColumn
  have hmem : (k, j) ∈ (Finset.univ.filter (fun p : Fin m × Fin m =>
      (p.1.val + p.2.val) % m = r.val)) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hk⟩
  rw [Finset.sum_eq_single (k, j)]
  · simp only [cfuncMSingle_A_self]
  · intro p hp hpne
    rw [Finset.mem_filter] at hp
    obtain ⟨a, b⟩ := p
    by_cases hbj : b = j
    · subst b
      have hpmod : (a.val + j.val) % m = r.val := hp.2
      have ha : a = k := by
        have hajlt : a.val + j.val < 2 * m := by omega
        have hkjlt : k.val + j.val < 2 * m := by omega
        have hpr : a.val + j.val = r.val + m * ((a.val + j.val) / m) := by
          have h := Nat.mod_add_div (a.val + j.val) m
          rw [hpmod] at h
          omega
        have hkr : k.val + j.val = r.val + m * ((k.val + j.val) / m) := by
          have h := Nat.mod_add_div (k.val + j.val) m
          rw [hk] at h
          exact h.symm
        have ha0 : (a.val + j.val) / m = 0 ∨ (a.val + j.val) / m = 1 := by
          have hlt : (a.val + j.val) / m < 2 :=
            Nat.div_lt_of_lt_mul (show a.val + j.val < m * 2 by
              rw [Nat.mul_comm]
              exact hajlt)
          have hqle : (a.val + j.val) / m ≤ 1 := Nat.lt_succ_iff.mp hlt
          rcases Nat.eq_zero_or_pos ((a.val + j.val) / m) with hq0 | hqpos
          · exact Or.inl hq0
          · exact Or.inr (by omega)
        have hk0 : (k.val + j.val) / m = 0 ∨ (k.val + j.val) / m = 1 := by
          have hlt : (k.val + j.val) / m < 2 :=
            Nat.div_lt_of_lt_mul (show k.val + j.val < m * 2 by
              rw [Nat.mul_comm]
              exact hkjlt)
          have hqle : (k.val + j.val) / m ≤ 1 := Nat.lt_succ_iff.mp hlt
          rcases Nat.eq_zero_or_pos ((k.val + j.val) / m) with hq0 | hqpos
          · exact Or.inl hq0
          · exact Or.inr (by omega)
        rcases ha0 with ha0 | ha0 <;> rcases hk0 with hk0 | hk0 <;>
          simp only [ha0, hk0, Nat.mul_zero, Nat.mul_one] at hpr hkr
        all_goals apply Fin.ext; omega
      subst a
      exact absurd rfl hpne
    · have hzero : (cfuncMSingle (D := D) j B).A b = 0 :=
        cfuncMSingle_A_ne j b B hbj
      rw [hzero]
      simp
  · intro hnot
    exact absurd hmem hnot

/-- 移位单项的精确 X-次数。 -/
theorem natDegree_mulMColumn_single_eq {m : ℕ} (hm : 0 < m) {D : F[X]}
    (hD : D ≠ 0) (u : Fin m → F[X]) {j k r : Fin m} {B : F[X]}
    (hk : (k.val + j.val) % m = r.val) (hu : u k ≠ 0) (hB : B ≠ 0) :
    (mulMColumn m D u (cfuncMSingle (D := D) j B).A r).natDegree
      = ((k.val + j.val) / m) * D.natDegree + (u k).natDegree + B.natDegree := by
  rw [mulMColumn_single_eq_of_mod_eq hm D u B hk]
  have hDq : D ^ ((k.val + j.val) / m) ≠ 0 := pow_ne_zero _ hD
  rw [Polynomial.natDegree_mul (mul_ne_zero hDq hu) hB,
    Polynomial.natDegree_mul hDq hu, Polynomial.natDegree_pow]

/-- **移位单项的精确权重恒等式**（`deg D=d`）。 -/
theorem kummerWeight_mulMColumn_single_eq {m d : ℕ} (hm : 0 < m) {D : F[X]}
    (hD0 : D ≠ 0) (hD : D.natDegree = d) (u : Fin m → F[X])
    {j k r : Fin m} {B : F[X]}
    (hk : (k.val + j.val) % m = r.val) (hu : u k ≠ 0) (hB : B ≠ 0) :
    kummerWeight d m r.val
        (mulMColumn m D u (cfuncMSingle (D := D) j B).A r)
      = kummerWeight d m k.val (u k) + j.val * d + m * B.natDegree := by
  rw [kummerWeight, natDegree_mulMColumn_single_eq hm hD0 u hk hu hB, hD]
  have hdiv := Nat.mod_add_div (k.val + j.val) m
  rw [hk] at hdiv
  unfold kummerWeight
  calc
    r.val * d + m * (((k.val + j.val) / m) * d + (u k).natDegree + B.natDegree)
        = (r.val + m * ((k.val + j.val) / m)) * d
            + m * ((u k).natDegree + B.natDegree) := by ring
    _ = (k.val + j.val) * d + m * ((u k).natDegree + B.natDegree) := by rw [hdiv]
    _ = (k.val * d + m * (u k).natDegree) + j.val * d + m * B.natDegree := by ring

end Kummer
end FormalDerivativeRiemann
