import FormalDerivativeRiemann.KummerWNonzeroGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Frobenius 单项式辅助函数 `W` 的非零性与点态公式（逻辑块 S72）

令 `e=p^E=mq+1`，`B_i=D^q(X^{a_i})^e`，并令
`W=Σ_i c_i·(y^{j_i}X^{a_i})^{(e)}`（循环卷积）。
本块证明：

* `v_i=j_i d+m deg B_i=e·(j_i d+m a_i)`；
* 若 `w_i=j_i d+m a_i` 严格递增，`t<e`，且 `c_i` 各列权重 `≤t`、
  `c_i₀` 的某列非零，则 `W` 非零；
* `WofMColumn` 与 `frobM` 逐项一致。

这里不负责选取非零 `c_i` 集合的最大指标、鸽巢碰撞或参数空间基数；
点态求和与全点消失属于下一块。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Frobenius 第 `j` 列单项式的底多项式 `D^{jq}X^{ae}`。 -/
noncomputable def frobMonoB (D : F[X]) (e q j a : ℕ) : F[X] :=
  D ^ (j * q) * (Polynomial.X ^ a) ^ e

/-- 一般辅助和的第 `r` 列。 -/
noncomputable def WofMColumn {m : ℕ} (D : F[X]) (e q : ℕ) {ι : Type*}
    (s : Finset ι) (c : ι → CFuncM m D) (j : ι → Fin m) (a : ι → ℕ)
    (r : Fin m) : F[X] :=
  ∑ i ∈ s, mulMColumn m D (c i).A
    (cfuncMSingle (D := D) (j i) (frobMonoB D e q (j i).val (a i))).A r

/-- Frobenius 单项式就是单列 `frobM`。 -/
theorem frobM_cfuncMSingle_X_pow {m e q : ℕ} (hm : 0 < m)
    (he : e = m * q + 1) (D : F[X]) (j : Fin m) (a : ℕ) :
    frobM D e (cfuncMSingle (D := D) j (Polynomial.X ^ a))
      = cfuncMSingle (D := D) j (frobMonoB D e q j.val a) := by
  have hq : kummerFrobDPow m e j.val = j.val * q := by
    have hje : j.val * e = j.val + m * (j.val * q) := by rw [he]; ring
    have hdiv : (j.val * e) / m = j.val * q := by
      rw [hje, Nat.add_comm]
      exact (Nat.mul_add_div hm (j.val * q) j.val).trans (by
        rw [Nat.div_eq_of_lt j.isLt, add_zero])
    simpa [kummerFrobDPow] using hdiv
  rw [frobM_cfuncMSingle (by omega : 0 < e), hq]
  rfl

/-- Frobenius 单项式底多项式非零。 -/
theorem frobMonoB_ne_zero {D : F[X]} (hD : D ≠ 0) {e : ℕ} (he : 0 < e)
    (q j a : ℕ) : frobMonoB (F := F) D e q j a ≠ 0 := by
  exact mul_ne_zero (pow_ne_zero (j * q) hD)
    (pow_ne_zero e (pow_ne_zero a Polynomial.X_ne_zero))

/-- `v_i=e·w_i` 的精确算术。 -/
theorem weight_frobMonoB {m d e q a : ℕ} (hm : 0 < m)
    (he : e = m * q + 1) {D : F[X]} (hD : D ≠ 0) (hdegD : D.natDegree = d)
    (j : Fin m) :
    j.val * d + m * (frobMonoB (F := F) D e q j.val a).natDegree
      = e * kummerWeight (F := F) d m j.val (Polynomial.X ^ a) := by
  have hX : (Polynomial.X ^ a : F[X]) ^ e ≠ 0 :=
    pow_ne_zero e (pow_ne_zero a Polynomial.X_ne_zero)
  have hDq : D ^ (j.val * q) ≠ 0 := pow_ne_zero (j.val * q) hD
  rw [frobMonoB, Polynomial.natDegree_mul hDq hX, Polynomial.natDegree_pow,
    Polynomial.natDegree_pow, hdegD, Polynomial.natDegree_X_pow]
  have hje : j.val * e = j.val + m * (j.val * q) := by rw [he]; ring
  unfold kummerWeight
  simp only [Polynomial.natDegree_X_pow]
  calc
    j.val * d + m * ((j.val * q) * d + e * a)
        = (j.val + m * (j.val * q)) * d + e * (m * a) := by ring
    _ = (j.val * e) * d + e * (m * a) := by rw [hje]
    _ = e * (j.val * d + m * a) := by ring

/-- **最高指标严格递增时 `W≠0`**。 -/
theorem WofMColumn_ne_zero_of_max_strictMono
    {m d e q t : ℕ} (hm : 0 < m) (he : e = m * q + 1) (ht : t < e)
    {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    {ι : Type*} (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (c : ι → CFuncM m D) (j : ι → Fin m) (a : ι → ℕ)
    (hc : ∀ i ∈ s, ∀ k : Fin m, kummerWeight d m k.val ((c i).A k) ≤ t)
    (hmono : ∀ i ∈ s, i ≠ i₀ →
      kummerWeight (F := F) d m (j i).val (Polynomial.X ^ a i)
        < kummerWeight (F := F) d m (j i₀).val (Polynomial.X ^ a i₀))
    (k₀ : Fin m) (hk₀ : (c i₀).A k₀ ≠ 0) :
    ∃ r : Fin m, WofMColumn D e q s c j a r ≠ 0 := by
  classical
  have hmain := exists_sum_mulMColumn_ne_zero_of_weight_gap
    hm hD0 hD s i₀ hi₀ c j (fun i => frobMonoB D e q (j i).val (a i)) t hc k₀ hk₀
    (frobMonoB_ne_zero hD0 (by omega) q (j i₀).val (a i₀)) ?_
  · obtain ⟨r, hr⟩ := hmain
    exact ⟨r, hr⟩
  · intro i hi hii
    have hv := weight_frobMonoB (a := a i) (q := q) hm he hD0 hD (j i)
    have hv₀ := weight_frobMonoB (a := a i₀) (q := q) hm he hD0 hD (j i₀)
    have hlt := hmono i hi hii
    rw [show t + (j i).val * d + m * (frobMonoB (F := F) D e q (j i).val (a i)).natDegree
        = t + ((j i).val * d + m * (frobMonoB (F := F) D e q (j i).val (a i)).natDegree) by omega,
      hv, hv₀]
    have hpos : 0 < e := by omega
    have hgap_mul : e * kummerWeight (F := F) d m (j i).val (X ^ a i) + e
        ≤ e * kummerWeight (F := F) d m (j i₀).val (X ^ a i₀) := by
      exact Nat.mul_le_mul_left e hlt
    have ht_lt_e : t < e := ht
    omega

/-- `WofMColumn` 与 `frobM` 逐项一致。 -/
theorem WofMColumn_eq_frobM {m e q : ℕ} (hm : 0 < m) (he : e = m * q + 1)
    {D : F[X]} {ι : Type*} (s : Finset ι) (c : ι → CFuncM m D)
    (j : ι → Fin m) (a : ι → ℕ) (r : Fin m) :
    WofMColumn D e q s c j a r
      = ∑ i ∈ s, mulMColumn m D (c i).A
          (frobM D e (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i))).A r := by
  apply Finset.sum_congr rfl
  intro i _
  rw [frobM_cfuncMSingle_X_pow hm he D (j i) (a i)]

end Kummer
end FormalDerivativeRiemann
