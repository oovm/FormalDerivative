import FormalDerivativeRiemann.KummerCFuncMEvalGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般结式范数的次数上界（逻辑块 S66）

Sylvester 矩阵的前 `m` 列来自 `g`，后 `n` 列来自 `f`。因此每个行列式项
至多包含 `m` 个 `g` 系数与 `n` 个 `f` 系数。若 `f` 的所有系数在底环中的
次数 `≤df`，`g` 的所有系数次数 `≤dg`，则

`deg_X Res_Y(f,g) ≤ n·df + m·dg`。

对 `f=Y^m-D`，所有系数的 X-次数至多 `deg D`；对 `g=cfuncMPoly u`，
各系数就是各列 `A_j`。于是得到 Bombieri 极点阶记账所需的粗上界。
本块不证明精确次数，也不处理最高次项抵消。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Sylvester 前 `m` 列（`g` 列）的元素次数至多 `dg`。 -/
theorem natDegree_sylvester_castAdd_le {R : Type*} [CommRing R]
    (f g : Polynomial (Polynomial R)) (m n dg : ℕ)
    (hg : ∀ k : ℕ, (g.coeff k).natDegree ≤ dg)
    (i : Fin (m + n)) (j : Fin m) :
    ((sylvester f g m n) i (Fin.castAdd n j) : Polynomial R).natDegree ≤ dg := by
  rw [sylvester]
  simp only [Matrix.of_apply, Fin.addCases_left]
  split_ifs
  · exact hg _
  · simp

/-- Sylvester 后 `n` 列（`f` 列）的元素次数至多 `df`。 -/
theorem natDegree_sylvester_natAdd_le {R : Type*} [CommRing R]
    (f g : Polynomial (Polynomial R)) (m n df : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).natDegree ≤ df)
    (i : Fin (m + n)) (j : Fin n) :
    ((sylvester f g m n) i (Fin.natAdd m j) : Polynomial R).natDegree ≤ df := by
  rw [sylvester]
  simp only [Matrix.of_apply, Fin.addCases_right]
  split_ifs
  · exact hf _
  · simp

/-- **结式的一般底多项式次数上界**：`deg Res ≤ n·df+m·dg`。 -/
theorem natDegree_resultant_le {R : Type*} [CommRing R]
    (f g : Polynomial (Polynomial R)) (m n df dg : ℕ)
    (hf : ∀ k : ℕ, (f.coeff k).natDegree ≤ df)
    (hg : ∀ k : ℕ, (g.coeff k).natDegree ≤ dg) :
    (resultant f g m n : Polynomial R).natDegree ≤ n * df + m * dg := by
  classical
  let M := sylvester f g m n
  have hentry : ∀ (σ : Equiv.Perm (Fin (m + n))) (i : Fin (m + n)),
      (M (σ i) i : Polynomial R).natDegree ≤
        if h : i.val < m then dg else df := by
    intro σ i
    induction i using Fin.addCases with
    | left j =>
      have hi : (Fin.castAdd n j).val < m := j.isLt
      simp only [hi, dif_pos]
      exact natDegree_sylvester_castAdd_le f g m n dg hg (σ _) j
    | right j =>
      have hi : ¬ (Fin.natAdd m j).val < m := by
        simp only [Fin.val_natAdd]
        omega
      simp only [hi, dif_neg, not_false_eq_true]
      exact natDegree_sylvester_natAdd_le f g m n df hf (σ _) j
  have hprod : ∀ σ : Equiv.Perm (Fin (m + n)),
      (∏ i : Fin (m + n), M (σ i) i : Polynomial R).natDegree ≤ m * dg + n * df := by
    intro σ
    calc
      (∏ i : Fin (m + n), M (σ i) i : Polynomial R).natDegree
          ≤ ∑ i : Fin (m + n), (M (σ i) i : Polynomial R).natDegree :=
        Polynomial.natDegree_prod_le Finset.univ _
      _ ≤ ∑ i : Fin (m + n), if i.val < m then dg else df := by
        apply Finset.sum_le_sum
        intro i _
        exact hentry σ i
      _ = m * dg + n * df := by
        rw [Fin.sum_univ_add]
        simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.lt_add_right,
          lt_add_iff_pos_right, zero_lt_one, if_true, Nat.add_lt_add_left,
          Fin.is_lt, if_false]
        simp [Finset.sum_const, Finset.card_fin, add_comm]
  rw [resultant, Matrix.det_apply']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro σ _
  calc
    ((↑↑(Equiv.Perm.sign σ) : Polynomial R) * ∏ i, M (σ i) i).natDegree
        ≤ (∏ i, M (σ i) i : Polynomial R).natDegree := by
      calc
        ((↑↑(Equiv.Perm.sign σ) : Polynomial R) * ∏ i, M (σ i) i).natDegree
            ≤ (↑↑(Equiv.Perm.sign σ) : Polynomial R).natDegree
                + (∏ i, M (σ i) i : Polynomial R).natDegree := Polynomial.natDegree_mul_le
        _ = (∏ i, M (σ i) i).natDegree := by simp
    _ ≤ m * dg + n * df := hprod σ
    _ = n * df + m * dg := by omega

/-- `Y^m-D` 的每个 `Y`-系数在 X 中的次数至多 `d`。 -/
theorem natDegree_kummerPolyY_coeff_le {m d : ℕ} (hm : 0 < m) {D : F[X]}
    (hD : D.natDegree ≤ d) (k : ℕ) :
    ((kummerPolyY m D).coeff k).natDegree ≤ d := by
  classical
  by_cases hk0 : k = 0
  · subst k
    rw [kummerPolyY, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      if_neg (by omega), Polynomial.coeff_C]
    simp only [if_pos rfl, map_sub, coeff_one, if_neg (by omega : m ≠ 0), zero_sub]
    rw [Polynomial.natDegree_neg]
    exact hD
  · by_cases hkm : k = m
    · subst k
      rw [kummerPolyY, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_pos rfl, Polynomial.coeff_C]
      simp [hm.ne']
    · rw [kummerPolyY, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        if_neg hkm, Polynomial.coeff_C, if_neg hk0]
      simp

/-- 各列次数不超过 `b` 时，`cfuncMPoly` 的所有 `Y`-系数次数不超过 `b`。 -/
theorem natDegree_cfuncMPoly_coeff_le {m b : ℕ} (hm : 0 < m)
    {D : F[X]} {u : CFuncM m D}
    (hu : ∀ j : Fin m, (u.A j).natDegree ≤ b) (k : ℕ) :
    ((cfuncMPoly u).coeff k).natDegree ≤ b := by
  classical
  by_cases hk : k < m
  · let j : Fin m := ⟨k, hk⟩
    rw [show (cfuncMPoly u).coeff k = u.A j from coeff_cfuncMPoly u j]
    exact hu j
  · have hzero : (cfuncMPoly u).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le (natDegree_cfuncMPoly_lt hm u) (Nat.le_of_not_gt hk))
    rw [hzero]
    simp

/-- **一般 Kummer 范数的次数界**：`deg Norm(u) ≤ deg_Y u·d + m·b`。 -/
theorem natDegree_normM_cfuncM_le {m b d : ℕ} (hm : 0 < m) {D : F[X]}
    (hD : D.natDegree ≤ d) {u : CFuncM m D}
    (hu : ∀ j : Fin m, (u.A j).natDegree ≤ b) :
    (normM m D (cfuncMPoly u)).natDegree
      ≤ (cfuncMPoly u).natDegree * d + m * b := by
  exact natDegree_resultant_le (kummerPolyY m D) (cfuncMPoly u)
    m (cfuncMPoly u).natDegree d b
    (natDegree_kummerPolyY_coeff_le hm hD)
    (natDegree_cfuncMPoly_coeff_le hm hu)

/-- 用列权重 `≤t` 表示的极点阶界：`deg Norm(u) ≤ (m−1)d+t`。 -/
theorem natDegree_normM_cfuncM_le_of_weight {m d t : ℕ} (hm : 0 < m)
    {D : F[X]} (hD : D.natDegree ≤ d) {u : CFuncM m D}
    (hu : ∀ j : Fin m, kummerWeight d m j.val (u.A j) ≤ t) :
    (normM m D (cfuncMPoly u)).natDegree ≤ (m - 1) * d + t := by
  have hb : ∀ j : Fin m, (u.A j).natDegree ≤ t / m := by
    intro j
    have hw := hu j
    unfold kummerWeight at hw
    apply (Nat.le_div_iff_mul_le hm).mpr
    have hle : m * (u.A j).natDegree ≤ t - j.val * d :=
      Nat.le_sub_of_add_le' hw
    have hle' : m * (u.A j).natDegree ≤ t :=
      hle.trans (Nat.sub_le _ _)
    simpa [Nat.mul_comm] using hle'
  have hdegY := natDegree_cfuncMPoly_lt hm u
  have hmain := natDegree_normM_cfuncM_le hm hD hb
  have hdiv : m * (t / m) ≤ t := by
    simpa [Nat.mul_comm] using Nat.div_mul_le_self t m
  have hdegYle : (cfuncMPoly u).natDegree ≤ m - 1 := by omega
  calc
    (normM m D (cfuncMPoly u)).natDegree
        ≤ (cfuncMPoly u).natDegree * d + m * (t / m) := hmain
    _ ≤ (m - 1) * d + t := by
      exact Nat.add_le_add (Nat.mul_le_mul_right d hdegYle) hdiv

end Kummer
end FormalDerivativeRiemann
