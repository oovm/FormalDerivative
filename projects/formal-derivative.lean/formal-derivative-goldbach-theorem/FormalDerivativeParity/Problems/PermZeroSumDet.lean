import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import FormalDerivativeParity.Problems.PermZeroSumFixed
import FormalDerivativeParity.Problems.PermZeroSumCriterion

/-!
# 零和空间上循环移位的行列式

设 $d=m+1$，$V_d=\{x:\mathrm{Fin}\,d\to\mathbb Q\mid \sum_i x_i=0\}$，$\sigma$ 为标准
$d$-循环（坐标下移：$(\sigma x)_k=x_{k-1}$，即前复合 $\mathrm{finRotate}^{-1}$）。本模块证明
$$\det(1-\sigma\mid V_d)=d.$$
这是 §3(2) 中 $J(S)=d\cdot\mathbf 1_{S\text{ 不可约}}$ 在单循环情形下的精确值：
$1-\sigma$ 在 $V_d$ 上的行列式恰为 $d$（不仅非零）。

证明路线：
1. 坐标等价 $V_d\simeq\mathbb Q^m$（$x\mapsto(x_1,\dots,x_m)$）把 $1-\sigma$ 化为显式线性映射；
2. 其标准矩阵为 `cycMat m`：第 $0$ 行为 $(2,1,\dots,1)$，第 $k+1$ 行为 $e_{k+1}-e_k$；
3. 列和变换（`Matrix.det_updateCol_sum`）把第 $0$ 列化为 $(m+1)e_0$，按第 $0$ 列展开后
   剩余余子式为下三角且对角全为 $1$，故行列式为 $m+1=d$。
-/

namespace FormalDerivativeParity
namespace PermZeroSumDet

open Finset

variable (m : ℕ)

/-- 坐标和（线性泛函）。 -/
def sumLM : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i : Fin (m + 1), LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) i

@[simp] lemma sumLM_apply (x : Fin (m + 1) → ℚ) : sumLM m x = ∑ i, x i := by
  simp [sumLM]

/-- 坐标循环下移：$x \mapsto x \circ \mathrm{finRotate}^{-1}$。 -/
def shift : (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) where
  toFun x := fun k => x ((finRotate (m + 1)).symm k)
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

@[simp] lemma shift_apply (x : Fin (m + 1) → ℚ) (k : Fin (m + 1)) :
    shift m x k = x ((finRotate (m + 1)).symm k) := rfl

/-- 零和子空间。 -/
def zeroSum : Submodule ℚ (Fin (m + 1) → ℚ) := LinearMap.ker (sumLM m)

lemma mem_zeroSum_iff {x : Fin (m + 1) → ℚ} : x ∈ zeroSum m ↔ ∑ i, x i = 0 := by
  simp [zeroSum]

/-- 循环下移保持零和。 -/
lemma sumLM_shift (x : Fin (m + 1) → ℚ) : sumLM m (shift m x) = sumLM m x := by
  simp only [sumLM_apply, shift_apply]
  exact Equiv.sum_comp (finRotate (m + 1)).symm x

/-- 循环下移在零和子空间上的限制。 -/
def sigmaV : zeroSum m →ₗ[ℚ] zeroSum m where
  toFun x := ⟨shift m x.1, by
    show sumLM m (shift m x.1) = 0
    rw [sumLM_shift]
    exact x.2⟩
  map_add' x y := by
    ext i
    simp [shift]
  map_smul' c x := by
    ext i
    simp [shift]

/-- 1 − σ 在零和子空间上。 -/
def tauV : zeroSum m →ₗ[ℚ] zeroSum m := LinearMap.id - sigmaV m

/-- 坐标读出：零和向量 ↦ (x₁,…,x_m)。 -/
def toFunV (x : zeroSum m) : Fin m → ℚ := fun i => x.1 i.succ

/-- 坐标写入：由 (y₁,…,y_m) 复原零和向量（x₀ = −∑y）。 -/
def ofFunV (y : Fin m → ℚ) : zeroSum m :=
  ⟨Fin.cases (-∑ i, y i) y, by
    show sumLM m (Fin.cases (-∑ i, y i) y) = 0
    rw [sumLM_apply, Fin.sum_univ_succ]
    simp⟩

lemma toFunV_ofFunV (y : Fin m → ℚ) : toFunV m (ofFunV m y) = y := by
  funext i
  simp [toFunV, ofFunV]

lemma ofFunV_toFunV (x : zeroSum m) : ofFunV m (toFunV m x) = x := by
  ext k
  by_cases hk : k = 0
  · subst hk
    have hx : sumLM m x.1 = 0 := x.2
    rw [sumLM_apply, Fin.sum_univ_succ] at hx
    simp only [ofFunV, Fin.cases_zero, toFunV]
    linarith
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk
    simp [ofFunV, toFunV]

/-- 零和子空间与 `Fin m → ℚ` 的坐标等价。 -/
def coordEquiv : zeroSum m ≃ₗ[ℚ] (Fin m → ℚ) where
  toFun := toFunV m
  invFun := ofFunV m
  left_inv := ofFunV_toFunV m
  right_inv := toFunV_ofFunV m
  map_add' x y := by funext i; rfl
  map_smul' c x := by funext i; rfl

/-- 坐标化后的 $1-\sigma$。 -/
def U : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) :=
  (coordEquiv m).toLinearMap ∘ₗ tauV m ∘ₗ (coordEquiv m).symm.toLinearMap

lemma succ_sub_one (m : ℕ) (i : Fin m) : (Fin.succ i : Fin (m + 1)) - 1 = Fin.castSucc i := by
  ext
  rw [Fin.val_sub_one_of_ne_zero]
  · simp
  · intro h
    simp at h

/-- $U$ 的逐点公式。 -/
lemma U_apply (y : Fin m → ℚ) (i : Fin m) :
    U m y i = y i - (if h : (i : ℕ) = 0 then -∑ j, y j else y ⟨(i : ℕ) - 1, by omega⟩) := by
  have hx : (ofFunV m y).1 i.succ = y i := by simp [ofFunV]
  have hcast : (ofFunV m y).1 (Fin.castSucc i) =
      (if h : (i : ℕ) = 0 then -∑ j, y j else y ⟨(i : ℕ) - 1, by omega⟩) := by
    by_cases hi : (i : ℕ) = 0
    · have h0 : (Fin.castSucc i : Fin (m + 1)) = 0 := by
        ext
        simpa using hi
      simp [ofFunV, hi, h0]
    · have hs : (Fin.castSucc i : Fin (m + 1)) = (⟨(i : ℕ) - 1, by omega⟩ : Fin m).succ := by
        ext
        simp
        omega
      simp [ofFunV, hi, hs]
  have hU : U m y i = (ofFunV m y).1 i.succ - (ofFunV m y).1 (Fin.castSucc i) := by
    show ((ofFunV m y).1 - shift m (ofFunV m y).1) i.succ = _
    rw [Pi.sub_apply, shift_apply, finRotate_symm_apply, succ_sub_one]
  rw [hU, hx, hcast]

/-- 循环矩阵（按行分类）：$1-\sigma$ 在坐标基下的矩阵。 -/
def cycMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => Fin.cases (if j = 0 then 2 else 1)
    (fun k => if j = Fin.succ k then 1 else if j = Fin.castSucc k then -1 else 0) i

/-- 单点基下的求和为 1。 -/
lemma sum_pi_single (m : ℕ) (j : Fin m) :
    (∑ i : Fin m, (Pi.single j (1 : ℚ) : Fin m → ℚ) i) = 1 := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma cycMat_zero (n : ℕ) (j : Fin (n+1)) : cycMat n 0 j = if j = 0 then 2 else 1 := rfl

lemma cycMat_succ (n : ℕ) (k : Fin n) (j : Fin (n+1)) :
    cycMat n (Fin.succ k) j =
      if j = Fin.succ k then 1 else if j = Fin.castSucc k then -1 else 0 := rfl

/-- 矩阵条目公式。 -/
lemma toMatrix'_U_succ (n : ℕ) : LinearMap.toMatrix' (U (n + 1)) = cycMat n := by
  classical
  ext i j
  rw [LinearMap.toMatrix'_apply, U_apply]
  have hsum : (∑ k : Fin (n+1), (Pi.single j (1 : ℚ) : Fin (n+1) → ℚ) k) = 1 := sum_pi_single (n+1) j
  rw [hsum]
  have hsingle : ∀ a : Fin (n+1), (Pi.single j (1 : ℚ) : Fin (n+1) → ℚ) a = if j = a then 1 else 0 := by
    intro a
    rw [Pi.single_apply]
    by_cases h : j = a <;> simp [h, eq_comm]
  cases i using Fin.cases with
  | zero =>
      rw [cycMat_zero]
      simp only [↓reduceDIte, Fin.val_zero]
      rw [hsingle]
      by_cases hj : j = 0
      · simp [hj] <;> norm_num
      · simp [hj]
  | succ k =>
      rw [cycMat_succ]
      have hne : (Fin.succ k : Fin (n+1)).val ≠ 0 := by simp
      rw [dite_eq_right hne]
      have hidx : (⟨(Fin.succ k : Fin (n+1)).val - 1, by omega⟩ : Fin (n+1)) = Fin.castSucc k := by
        ext
        simp
      rw [hidx, hsingle, hsingle]
      have hsc : ¬ ((Fin.succ k : Fin (n+1)) = Fin.castSucc k) := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have hcs : ¬ ((Fin.castSucc k : Fin (n+1)) = Fin.succ k) := fun h => hsc h.symm
      by_cases h1 : j = Fin.succ k
      · simp [h1, hsc]
      · by_cases h3 : j = Fin.castSucc k
        · simp [h3, hcs]
        · simp [h1, h3]

/-- 行和。 -/
lemma cycMat_row_sum (n : ℕ) (i : Fin (n+1)) :
    ∑ j, cycMat n i j = if i = 0 then ((n : ℚ) + 2) else 0 := by
  classical
  cases i using Fin.cases with
  | zero =>
      rw [if_pos rfl]
      have hterm : ∀ j : Fin (n+1), cycMat n 0 j = (1:ℚ) + (if j = 0 then 1 else 0) := by
        intro j
        rw [cycMat_zero]
        by_cases h : j = 0
        · simp [h] <;> norm_num
        · simp [h] <;> norm_num
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      have hsum : (∑ j : Fin (n+1), (if j = 0 then (1:ℚ) else 0)) = 1 := by
        rw [Finset.sum_eq_single (0 : Fin (n+1))]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hsum]
      ring
  | succ k =>
      rw [if_neg (Fin.succ_ne_zero k)]
      have hsc : ¬ ((Fin.succ k : Fin (n+1)) = Fin.castSucc k) := by
        intro h
        have := congrArg Fin.val h
        simp at this
      have hcs : ¬ ((Fin.castSucc k : Fin (n+1)) = Fin.succ k) := fun h => hsc h.symm
      have hterm : ∀ j : Fin (n+1),
          cycMat n (Fin.succ k) j =
            (if j = Fin.succ k then (1:ℚ) else 0) - (if j = Fin.castSucc k then 1 else 0) := by
        intro j
        rw [cycMat_succ]
        by_cases h1 : j = Fin.succ k
        · simp [h1, hsc]
        · by_cases h3 : j = Fin.castSucc k
          · simp [h3, hcs]
          · simp [h1, h3]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_sub_distrib]
      have hs1 : (∑ j : Fin (n+1), (if j = Fin.succ k then (1:ℚ) else 0)) = 1 := by
        rw [Finset.sum_eq_single (Fin.succ k)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs2 : (∑ j : Fin (n+1), (if j = Fin.castSucc k then (1:ℚ) else 0)) = 1 := by
        rw [Finset.sum_eq_single (Fin.castSucc k)]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hs1, hs2]
      ring

/-- 删除第 0 行与第 0 列后的子矩阵是下三角矩阵。 -/
lemma cycMat_minor_lower (n : ℕ) : ((cycMat n).submatrix Fin.succ Fin.succ).IsLowerTriangular := by
  intro i j hij
  have hij' : i < j := by simpa using hij
  have hijv : (i : ℕ) < (j : ℕ) := by simpa using hij'
  simp only [Matrix.submatrix_apply]
  rw [cycMat_succ]
  have h1 : ¬ ((Fin.succ j : Fin (n+1)) = Fin.succ i) := by
    intro h
    have hv : (j : ℕ) = (i : ℕ) := by simpa using congrArg Fin.val h
    omega
  have h2 : ¬ ((Fin.succ j : Fin (n+1)) = Fin.castSucc i) := by
    intro h
    have hv : (j : ℕ) + 1 = (i : ℕ) := by simpa using congrArg Fin.val h
    omega
  simp [h1, h2]

/-- 子矩阵对角元为 1。 -/
lemma cycMat_minor_diag (n : ℕ) (i : Fin n) :
    (cycMat n).submatrix Fin.succ Fin.succ i i = 1 := by
  simp only [Matrix.submatrix_apply]
  rw [cycMat_succ]
  simp

/-- 循环矩阵的行列式为 $n+2$。 -/
lemma cycMat_det (n : ℕ) : (cycMat n).det = (n : ℚ) + 2 := by
  classical
  have hrow : ∀ i : Fin (n+1), ∑ j, cycMat n i j = if i = 0 then ((n:ℚ)+2) else 0 :=
    fun i => cycMat_row_sum n i
  have h1 : (cycMat n).det = ((cycMat n).updateCol 0 (fun k => ∑ i, cycMat n k i)).det := by
    have := Matrix.det_updateCol_sum (cycMat n) 0 (fun _ => (1:ℚ))
    simpa using this.symm
  have h2 : (cycMat n).updateCol 0 (fun k => ∑ i, cycMat n k i)
      = (cycMat n).updateCol 0 (fun k => if k = 0 then ((n:ℚ)+2) else 0) := by
    ext i j
    by_cases hj : j = 0
    · subst hj
      simp [hrow i]
    · simp [hj]
  have hminor : ((cycMat n).updateCol 0 (fun k => if k = 0 then ((n:ℚ)+2) else 0)).submatrix Fin.succ Fin.succ
      = (cycMat n).submatrix Fin.succ Fin.succ := by
    ext i j
    simp [Matrix.submatrix_apply]
  have h3 : ((cycMat n).updateCol 0 (fun k => if k = 0 then ((n:ℚ)+2) else 0)).det
      = ((n:ℚ)+2) * ((cycMat n).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · simp [hminor]
    · intro b _ hb
      simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have htri := cycMat_minor_lower n
  have hprod : ((cycMat n).submatrix Fin.succ Fin.succ).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    apply Finset.prod_eq_one
    intro i _
    exact cycMat_minor_diag n i
  rw [h1, h2, h3, hprod]
  ring

/-- **零和空间上 $1-\sigma$ 的行列式为 $m+1$**。 -/
theorem det_tauV (m : ℕ) : LinearMap.det (tauV m) = (m : ℚ) + 1 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    haveI : Subsingleton (zeroSum 0) := ⟨fun x y => by
      ext k
      have hx : x.1 0 = 0 := by
        have h : sumLM 0 x.1 = 0 := x.2
        rw [sumLM_apply, Fin.sum_univ_one] at h
        simpa using h
      have hy : y.1 0 = 0 := by
        have h : sumLM 0 y.1 = 0 := y.2
        rw [sumLM_apply, Fin.sum_univ_one] at h
        simpa using h
      have hk : k = 0 := Fin.ext (by have := k.isLt; omega)
      rw [hk, hx, hy]⟩
    rw [LinearMap.det_eq_one_of_subsingleton]
    norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hconj : LinearMap.det (U (n+1)) = LinearMap.det (tauV (n+1)) := by
      simpa [U] using LinearMap.det_conj (tauV (n+1)) (coordEquiv (n+1))
    rw [← hconj, ← LinearMap.det_toMatrix', toMatrix'_U_succ, cycMat_det]
    push_cast
    ring

/-- 以维数 $d=n+1$ 表述：$\det(1-\sigma\mid V_d)=d$。 -/
theorem det_tauV_succ (n : ℕ) : LinearMap.det (tauV n) = ((n + 1 : ℕ) : ℚ) := by
  rw [det_tauV]
  push_cast
  ring

/-! ### 任意全循环的共轭归约 -/

/-- 置换前复合线性映射：$(\pi\cdot x)_k = x(\pi^{-1}k)$。 -/
def permLM (e : Equiv.Perm (Fin (m + 1))) :
    (Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin (m + 1) → ℚ) where
  toFun x := fun k => x (e.symm k)
  map_add' x y := by ext k; rfl
  map_smul' c x := by ext k; rfl

@[simp] lemma permLM_apply (e : Equiv.Perm (Fin (m + 1)))
    (x : Fin (m + 1) → ℚ) (k : Fin (m + 1)) :
    permLM m e x k = x (e.symm k) := rfl

lemma permLM_mul (e₁ e₂ : Equiv.Perm (Fin (m + 1))) :
    permLM m (e₁ * e₂) = (permLM m e₁).comp (permLM m e₂) := rfl

lemma sumLM_permLM (e : Equiv.Perm (Fin (m + 1))) (x : Fin (m + 1) → ℚ) :
    sumLM m (permLM m e x) = sumLM m x := by
  simp only [sumLM_apply, permLM_apply]
  exact Equiv.sum_comp e.symm x

/-- 任意置换在零和子空间上的作用。 -/
def sigmaOf (π : Equiv.Perm (Fin (m + 1))) : zeroSum m →ₗ[ℚ] zeroSum m where
  toFun x := ⟨permLM m π x.1, by
    show sumLM m (permLM m π x.1) = 0
    rw [sumLM_permLM]
    exact x.2⟩
  map_add' x y := by
    ext k
    simp [permLM]
  map_smul' c x := by
    ext k
    simp [permLM]

/-- 任意置换对应的 $1-\sigma$。 -/
def tauOf (π : Equiv.Perm (Fin (m + 1))) : zeroSum m →ₗ[ℚ] zeroSum m :=
  LinearMap.id - sigmaOf m π

/-- 标准旋转对应的 `sigmaOf` 就是 `sigmaV`。 -/
lemma sigmaOf_finRotate : sigmaOf m (finRotate (m + 1)) = sigmaV m := rfl

/-- 标准旋转对应的 `tauOf` 就是 `tauV`。 -/
lemma tauOf_finRotate : tauOf m (finRotate (m + 1)) = tauV m := rfl

/-- 置换在零和子空间上的线性等价。 -/
def permSubEquiv (e : Equiv.Perm (Fin (m + 1))) : zeroSum m ≃ₗ[ℚ] zeroSum m where
  toFun := sigmaOf m e
  invFun := sigmaOf m e⁻¹
  left_inv x := by
    ext k
    show x.1 (e.symm ((e⁻¹).symm k)) = x.1 k
    rw [show (e⁻¹).symm = e from rfl]
    simp
  right_inv x := by
    ext k
    show x.1 ((e⁻¹).symm (e.symm k)) = x.1 k
    rw [show (e⁻¹).symm = e from rfl]
    simp
  map_add' := (sigmaOf m e).map_add
  map_smul' := (sigmaOf m e).map_smul

@[simp] lemma sigmaOf_apply (π : Equiv.Perm (Fin (m + 1))) (x : zeroSum m) (k : Fin (m + 1)) :
    (sigmaOf m π x).1 k = x.1 (π.symm k) := rfl

@[simp] lemma permSubEquiv_apply (e : Equiv.Perm (Fin (m + 1))) (x : zeroSum m) :
    permSubEquiv m e x = sigmaOf m e x := rfl

@[simp] lemma permSubEquiv_symm_apply (e : Equiv.Perm (Fin (m + 1))) (x : zeroSum m) :
    (permSubEquiv m e).symm x = sigmaOf m e⁻¹ x := rfl

/-- 共轭置换对应的 $1-\sigma$ 共轭。 -/
lemma tauOf_conj (c ρ : Equiv.Perm (Fin (m + 1))) :
    tauOf m (c * ρ * c⁻¹) =
      (permSubEquiv m c).toLinearMap ∘ₗ tauOf m ρ ∘ₗ
        (permSubEquiv m c).symm.toLinearMap := by
  ext x k
  show (tauOf m (c * ρ * c⁻¹) x).1 k =
    ((permSubEquiv m c) (tauOf m ρ ((permSubEquiv m c).symm x))).1 k
  rw [permSubEquiv_symm_apply]
  simp only [tauOf, LinearMap.sub_apply, LinearMap.id_apply, Submodule.coe_sub, Pi.sub_apply,
    sigmaOf_apply, permSubEquiv_apply]
  rw [show (c * ρ * c⁻¹).symm k = c (ρ.symm (c.symm k)) from rfl]
  rw [show (c⁻¹).symm = c from rfl]
  simp

/-- **任意全循环的精确值**：$d=m+1\ge2$，$\pi$ 为覆盖全部点的单循环，则
$\det(1-\sigma_\pi\mid V_d)=d$。 -/
theorem det_tauOf_of_isCycle {m : ℕ} (hm : 0 < m)
    (π : Equiv.Perm (Fin (m + 1))) (hcyc : π.IsCycle)
    (hsup : π.support = Finset.univ) :
    LinearMap.det (tauOf m π) = (m : ℚ) + 1 := by
  classical
  have h2 : 2 ≤ m + 1 := by omega
  have hρ : (finRotate (m + 1)).IsCycle := isCycle_finRotate_of_le h2
  have hsupp : (finRotate (m + 1)).support = Finset.univ := support_finRotate_of_le h2
  have hcard : #(finRotate (m + 1)).support = #π.support := by
    rw [hsupp, hsup]
  obtain ⟨c, hc⟩ := isConj_iff.mp (hρ.isConj hcyc hcard)
  rw [← hc, tauOf_conj, LinearMap.det_conj]
  exact det_tauV m

/-- **非传递置换的行列式为零**：若 $\pi$ 有两个不同的循环类，则 $\det(1-\sigma_\pi\mid V_d)=0$。 -/
theorem det_tauOf_eq_zero_of_not_transitive {m : ℕ}
    (π : Equiv.Perm (Fin (m + 1)))
    (h : ∃ i j : Fin (m + 1), ¬ π.SameCycle i j) :
    LinearMap.det (tauOf m π) = 0 := by
  classical
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  obtain ⟨x, hsum, hinv, hne⟩ :=
    FormalDerivativeParity.exists_fixed_zeroSum_of_not_transitive (d := m + 1) π h
  let y : zeroSum m := ⟨x, by
    show sumLM m x = 0
    rw [sumLM_apply]
    exact hsum⟩
  have hyne : y ≠ 0 := fun hy => hne (congrArg Subtype.val hy)
  have hmem : y ∈ LinearMap.ker (tauOf m π) := by
    rw [LinearMap.mem_ker, tauOf, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    ext k
    show x k = x (π.symm k)
    have hk := hinv (π.symm k)
    simpa using hk
  intro hker
  have hbot : y ∈ (⊥ : Submodule ℚ (zeroSum m)) := hker ▸ hmem
  exact hyne (by simpa using hbot)

/-- **$J$ 的完整公式**：$d=m+1\ge2$ 时，
$\det(1-\sigma_\pi\mid V_d)=d$ 当且仅当 $\pi$ 传递（覆盖全部点的单循环），否则为 $0$。 -/
theorem det_tauOf_eq_ite {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin (m + 1))) :
    LinearMap.det (tauOf m π) =
      if (∀ i j : Fin (m + 1), π.SameCycle i j) then (m : ℚ) + 1 else 0 := by
  classical
  by_cases h : ∀ i j : Fin (m + 1), π.SameCycle i j
  · rw [if_pos h]
    obtain ⟨hcyc, hsup⟩ :=
      FormalDerivativeParity.isCycle_support_of_forall_sameCycle (by omega) π h
    exact det_tauOf_of_isCycle hm π hcyc hsup
  · rw [if_neg h]
    apply det_tauOf_eq_zero_of_not_transitive
    push Not at h
    exact h

end PermZeroSumDet
end FormalDerivativeParity
