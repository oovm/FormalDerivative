import FormalDerivativeRiemann.KummerShiftGen

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 辅助函数和的最高权重非零判据（逻辑块 S71）

设 `W_r=Σ_i (c_i*s_i)_r`，每个 `s_i` 只有第 `j_i` 列 `B_i`，并记
`v_i=j_i d+m deg B_i`。若选定 `i₀` 及 `k₀`（`c_i₀,k₀≠0`），且其他项满足
`w_k(c_i)+v_i < v_i₀` 的统一间隙 `t+v_i<v_i₀`，则在输出列
`r=(k₀+j₀)%m` 上：

* `i₀` 项的次数为 `N`，其权重为 `w_k₀(c_i₀)+v_i₀≥v_i₀`；
* 其他项次数 `<N`，故 `N` 次系数为零；
* `W_r` 的 `N` 次系数等于 `i₀` 项的首项系数，非零。

因此 `W_r≠0`，从而整个分量函数非零。对 Frobenius 单列，
`v_i=e·(j_i d+m deg A_i)`，所以 `t<e` 且 `e·w_{j_i}` 的严格间隔足以给出
所需间隙。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- **非零移位输出的权重上界**：`w_r((u*s)_r)≤t+v_j`。 -/
theorem kummerWeight_mulMColumn_single_le_of_ne_zero
    {m d t : ℕ} (hm : 0 < m) {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    (u : Fin m → F[X]) {j r : Fin m} {B : F[X]}
    (hu : ∀ k : Fin m, kummerWeight d m k.val (u k) ≤ t)
    (hne : mulMColumn m D u (cfuncMSingle (D := D) j B).A r ≠ 0) :
    kummerWeight d m r.val
      (mulMColumn m D u (cfuncMSingle (D := D) j B).A r)
      ≤ t + (j.val * d + m * B.natDegree) := by
  classical
  let S := (Finset.univ.filter (fun p : Fin m × Fin m =>
    (p.1.val + p.2.val) % m = r.val))
  have hsum : ∑ p ∈ S, D ^ ((p.1.val + p.2.val) / m) * u p.1
      * (cfuncMSingle (D := D) j B).A p.2 ≠ 0 := hne
  have hex : ∃ p ∈ S, D ^ ((p.1.val + p.2.val) / m) * u p.1
      * (cfuncMSingle (D := D) j B).A p.2 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hsum
    exact Finset.sum_eq_zero (fun p hp => h p hp)
  obtain ⟨p, hp, hprod⟩ := hex
  obtain ⟨a, b⟩ := p
  rw [Finset.mem_filter] at hp
  have hbj : b = j := by
    by_contra hbj
    rw [cfuncMSingle_A_ne j b B hbj] at hprod
    simp at hprod
  subst b
  have hua : u a ≠ 0 := by
    intro h
    rw [h, mul_zero, zero_mul] at hprod
    exact hprod rfl
  have hB : B ≠ 0 := by
    intro h
    subst B
    simp only [cfuncMSingle_A_self] at hprod
    exact hprod (by simp)
  have hmod : (a.val + j.val) % m = r.val := hp.2
  have hw := kummerWeight_mulMColumn_single_eq hm hD0 hD u hmod hua hB
  calc
    kummerWeight d m r.val
        (mulMColumn m D u (cfuncMSingle (D := D) j B).A r)
        = kummerWeight d m a.val (u a) + j.val * d + m * B.natDegree := hw
    _ ≤ t + (j.val * d + m * B.natDegree) := by
      have hua' := hu a
      omega

/-- **唯一最高权重项的系数非零判据**。 -/
theorem exists_sum_mulMColumn_ne_zero_of_weight_gap
    {m d : ℕ} (hm : 0 < m) {D : F[X]} (hD0 : D ≠ 0) (hD : D.natDegree = d)
    {ι : Type*} (s : Finset ι) (i₀ : ι) (hi₀ : i₀ ∈ s)
    (c : ι → CFuncM m D) (j : ι → Fin m) (B : ι → F[X])
    (t : ℕ) (hc : ∀ i ∈ s, ∀ k : Fin m, kummerWeight d m k.val ((c i).A k) ≤ t)
    (k₀ : Fin m) (hk₀ : (c i₀).A k₀ ≠ 0) (hB₀ : B i₀ ≠ 0)
    (hgap : ∀ i ∈ s, i ≠ i₀ → c i ≠ 0 →
      t + (j i).val * d + m * (B i).natDegree
        < (j i₀).val * d + m * (B i₀).natDegree) :
    ∃ r : Fin m,
      (∑ i ∈ s, mulMColumn m D (c i).A (cfuncMSingle (D := D) (j i) (B i)).A r) ≠ 0 := by
  classical
  let r : Fin m := ⟨(k₀.val + (j i₀).val) % m, Nat.mod_lt _ hm⟩
  let T : ι → F[X] := fun i =>
    mulMColumn m D (c i).A (cfuncMSingle (D := D) (j i) (B i)).A r
  let N : ℕ := (T i₀).natDegree
  have hmod0 : (k₀.val + (j i₀).val) % m = r.val := rfl
  have hT0ne : T i₀ ≠ 0 := by
    dsimp only [T]
    rw [mulMColumn_single_eq_of_mod_eq hm D (c i₀).A (B i₀) hmod0]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hD0) hk₀) hB₀
  have hw0 := kummerWeight_mulMColumn_single_eq hm hD0 hD (c i₀).A
    hmod0 hk₀ hB₀
  have hw0ge : (j i₀).val * d + m * (B i₀).natDegree
      ≤ r.val * d + m * N := by
    have heq : r.val * d + m * N
        = kummerWeight d m k₀.val ((c i₀).A k₀)
          + (j i₀).val * d + m * (B i₀).natDegree := hw0
    omega
  have hother_coeff : ∀ i ∈ s, i ≠ i₀ → (T i).coeff N = 0 := by
    intro i hi hii
    by_cases hTi : T i = 0
    · rw [hTi, Polynomial.coeff_zero]
    · have hci : c i ≠ 0 := by
        intro hc0
        apply hTi
        dsimp only [T]
        have hzero : (c i).A = fun _ => 0 := by
          rw [hc0]
          funext k
          exact CFuncM.zero_A k
        unfold mulMColumn
        rw [hzero]
        simp only [zero_mul, mul_zero, Finset.sum_const_zero]
      have hw := kummerWeight_mulMColumn_single_le_of_ne_zero
        hm hD0 hD (c i).A (hc i hi) hTi
      have hgap_i := hgap i hi hii hci
      have hri : r.val * d + m * (T i).natDegree
          < r.val * d + m * N := by
        calc
          r.val * d + m * (T i).natDegree = kummerWeight d m r.val (T i) := rfl
          _ ≤ t + ((j i).val * d + m * (B i).natDegree) := hw
          _ = t + (j i).val * d + m * (B i).natDegree := by omega
          _ < (j i₀).val * d + m * (B i₀).natDegree := hgap_i
          _ ≤ r.val * d + m * N := hw0ge
      have hmul : m * (T i).natDegree < m * N := by omega
      have hlt : (T i).natDegree < N := (Nat.mul_lt_mul_left hm).mp hmul
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  refine ⟨r, ?_⟩
  intro hzero
  have hcoeff : (∑ i ∈ s, T i).coeff N = (T i₀).coeff N := by
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i₀]
    · intro i hi hii
      exact hother_coeff i hi hii
    · intro hnot
      exact absurd hi₀ hnot
  have hsum0 : ∑ i ∈ s, T i = 0 := hzero
  rw [hsum0, Polynomial.coeff_zero] at hcoeff
  have hlead : (T i₀).coeff N ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hT0ne
  exact hlead hcoeff.symm

end Kummer
end FormalDerivativeRiemann
