import Mathlib.Data.ZMod.IntUnitsPower
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.LinearCombination.Lemmas

/-!
# 判别式奇偶接口的抽象核（Frobenius–Vandermonde）

本模块交付通用判别式奇偶接口（偶次首一不可约 $\Rightarrow$ 判别式非平方）的
**可复用抽象核**，与具体域无关：

* `not_isSquare_of_aut_neg`：若 $K$-自同构 $\sigma$ 把 $\Delta$ 变为 $-\Delta$，
  $\Delta^2=c\in K$、$\Delta\ne0$、$2\ne0$，则 $c$ 在 $K$ 中不是平方；
* `det_vandermonde_finRotate`：Vandermonde 行列式在循环移动下的符号
  $\det\mathrm{VDM}(r\circ\mathrm{finRotate})=(-1)^{n-1}\det\mathrm{VDM}(r)$；
* `frobenius_vandermonde_sign`：若 $\sigma$ 把点集 $r$ 循环移位，则
  $\sigma(\det\mathrm{VDM}\,r)=-\det\mathrm{VDM}\,r$（$n$ 偶）；
* `not_isSquare_of_vandermonde_cycle`：上述两条的合成——循环 Vandermonde 的平方
  （来自 $K$ 的元素）在 $K$ 中不是平方。

后续把这些结果实例化到「$L$ 为 $P$ 的分裂域、$r$ 为 $P$ 的根、$\sigma$ 为 Frobenius、
$\det\mathrm{VDM}(r)^2=\operatorname{disc}P$」即得接口本身。
-/

namespace FormalDerivativeParity

open Matrix

/-- **抽象奇偶引理**：若域扩张 $L/K$ 带 $K$-自同构 $\sigma$，$\Delta\in L$ 满足
$\Delta^2 = c$（$c\in K$）、$\Delta\ne0$、$\sigma\Delta=-\Delta$ 且 $2\ne0$，
则 $c$ 在 $K$ 中不是平方。 -/
theorem not_isSquare_of_aut_neg {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) (c : K) (Δ : L)
    (hsq : Δ ^ 2 = algebraMap K L c) (hne : Δ ≠ 0)
    (hsign : σ Δ = -Δ) (h2 : (2 : L) ≠ 0) : ¬ IsSquare c := by
  rintro ⟨s, rfl⟩
  have h : Δ ^ 2 = (algebraMap K L s) ^ 2 := by
    rw [hsq, map_mul, pow_two]
  have hfac : (Δ - algebraMap K L s) * (Δ + algebraMap K L s) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hfac with h1 | h1
  · have heq : Δ = algebraMap K L s := sub_eq_zero.mp h1
    have hfix : σ Δ = Δ := by
      rw [heq]
      exact σ.commutes s
    rw [hsign] at hfix
    have hsum : Δ + Δ = 0 := by
      linear_combination -hfix
    have hzero : (2 : L) * Δ = 0 := by
      rw [two_mul]
      exact hsum
    rcases mul_eq_zero.mp hzero with h2' | h0
    · exact h2 h2'
    · exact hne h0
  · have heq : Δ = -algebraMap K L s := by
      linear_combination h1
    have hfix : σ Δ = Δ := by
      rw [heq, map_neg, σ.commutes s]
    rw [hsign] at hfix
    have hsum : Δ + Δ = 0 := by
      linear_combination -hfix
    have hzero : (2 : L) * Δ = 0 := by
      rw [two_mul]
      exact hsum
    rcases mul_eq_zero.mp hzero with h2' | h0
    · exact h2 h2'
    · exact hne h0

/-- **Vandermonde 行列式的循环移动**：对任意交换环 $L$ 与 $r:\mathrm{Fin}\,n\to L$，
$$\det\mathrm{VDM}(r\circ\mathrm{finRotate}) = \operatorname{sign}(\mathrm{finRotate})\cdot\det\mathrm{VDM}(r).$$ -/
theorem det_vandermonde_finRotate {L : Type*} [CommRing L] (n : ℕ) (r : Fin n → L) :
    (Matrix.vandermonde (fun i => r (finRotate n i))).det =
      (Equiv.Perm.sign (finRotate n) : ℤ) • (Matrix.vandermonde r).det := by
  have hsub : Matrix.vandermonde (fun i => r (finRotate n i)) =
      (Matrix.vandermonde r).submatrix (finRotate n) id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute, zsmul_eq_mul]

/-- **Frobenius 符号引理**：若域自同构 $\sigma$ 把点集 $r$ 循环移位
（$\sigma(r_i)=r_{i+1}$），$n$ 偶，则 $\sigma(\det\mathrm{VDM}\,r)=-\det\mathrm{VDM}\,r$。 -/
theorem frobenius_vandermonde_sign {L : Type*} [Field L] (σ : L ≃+* L) {n : ℕ}
    (hn : Even n) (hn1 : 1 ≤ n) (r : Fin n → L) (hσ : ∀ i, σ (r i) = r (finRotate n i)) :
    σ (Matrix.vandermonde r).det = - (Matrix.vandermonde r).det := by
  have hmap : σ (Matrix.vandermonde r).det =
      (Matrix.vandermonde (fun i => σ (r i))).det := by
    rw [RingEquiv.map_det]
    congr 1
    ext i j
    simp [Matrix.vandermonde]
  rw [hmap]
  have hr : (fun i => σ (r i)) = fun i => r (finRotate n i) := funext hσ
  rw [hr, det_vandermonde_finRotate]
  have hodd : Odd (n - 1) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k - 1, by omega⟩
  have hsign : ((Equiv.Perm.sign (finRotate n) : ℤ) : L) = -1 := by
    rw [sign_finRotate]
    have hval : ((((-1 : ℤˣ) ^ (n - 1)) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (n - 1) := by
      rw [Units.val_pow_eq_pow_val]
      simp
    rw [hval]
    push_cast
    exact hodd.neg_one_pow
  rw [zsmul_eq_mul, hsign]
  ring

/-- **循环 Vandermonde 的奇偶结论**：若 $K$-自同构 $\sigma$ 把点集循环移位，$n$ 偶，
且 $\det\mathrm{VDM}(r)^2$ 来自 $K$ 的元素 $c$，则 $c$ 在 $K$ 中不是平方。 -/
theorem not_isSquare_of_vandermonde_cycle {K L : Type*} [Field K] [Field L] [Algebra K L]
    (σ : L ≃ₐ[K] L) {n : ℕ} (hn : Even n) (hn1 : 1 ≤ n) (r : Fin n → L)
    (hσ : ∀ i, σ (r i) = r (finRotate n i))
    (c : K) (hc : (Matrix.vandermonde r).det ^ 2 = algebraMap K L c)
    (hne : (Matrix.vandermonde r).det ≠ 0) (h2 : (2 : L) ≠ 0) : ¬ IsSquare c :=
  not_isSquare_of_aut_neg σ c _ hc hne
    (frobenius_vandermonde_sign σ.toRingEquiv hn hn1 r hσ) h2

end FormalDerivativeParity
