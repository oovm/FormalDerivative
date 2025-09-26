import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Hasse 导数（25 号 · 第 1 步·下）

以二项式系数定义 `∂⁽ʲ⁾(X^n) = C(n,j) X^(n-j)`，对任意特征有效，
不需要除以阶乘。特征 `p` 下：

* `∂⁽¹⁾(X^p) = 0`（`C(p,1) = p ≡ 0`）；
* `∂⁽ᵖ⁾(X^p) = 1`（`C(p,p) = 1`）；
* `0 < j < p` 时 `∂⁽ʲ⁾(X^p) = 0`（`p ∣ C(p,j)`）。

因此 Hasse 导数能区分 `X^p` 与常数，而普通导子不能。按 25 号：
这本身不构成超越性证明；乘积公式与跨特征应用另列逻辑块。
-/

namespace FormalDerivativeSchanuel
namespace Positive

open Polynomial

/-- 第 `j` 阶 Hasse 导数：系数平移并按二项式系数加权。 -/
noncomputable def hasse {R : Type*} [CommSemiring R] (j : ℕ) (f : Polynomial R) :
    Polynomial R :=
  ∑ i ∈ Finset.range (f.natDegree + 1),
    monomial i ((Nat.choose (i + j) j : R) * f.coeff (i + j))

/-- Hasse 导数的系数刻画：`(∂⁽ʲ⁾f).coeff m = C(m+j, j) · f.coeff (m+j)`。 -/
theorem coeff_hasse {R : Type*} [CommSemiring R] (j : ℕ) (f : Polynomial R) (m : ℕ) :
    (hasse j f).coeff m = (Nat.choose (m + j) j : R) * f.coeff (m + j) := by
  unfold hasse
  rw [Polynomial.finsetSum_coeff]
  rw [Finset.sum_congr rfl (fun i _ => Polynomial.coeff_monomial_apply)]
  by_cases hm : m ≤ f.natDegree
  · rw [Finset.sum_ite_eq']
    simp [Finset.mem_range, hm]
  · have hne : ∀ i ∈ Finset.range (f.natDegree + 1), ¬(i = m) := by
      intro i hi h
      subst h
      simp only [Finset.mem_range] at hi
      omega
    rw [Finset.sum_congr rfl (fun i hi => ite_eq_right (hne i hi)), Finset.sum_const_zero]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < m + j), mul_zero]

/-- `∂⁽⁰⁾` 是恒等映射。 -/
@[simp]
theorem hasse_zero {R : Type*} [CommSemiring R] (f : Polynomial R) : hasse 0 f = f := by
  ext m
  rw [coeff_hasse, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]

/-- `∂⁽¹⁾` 是普通导数。 -/
theorem hasse_one {R : Type*} [CommSemiring R] (f : Polynomial R) :
    hasse 1 f = f.derivative := by
  ext m
  rw [coeff_hasse, Polynomial.coeff_derivative, Nat.choose_one_right, mul_comm,
    Nat.cast_add, Nat.cast_one]

/-- Hasse 导数在单项式上的取值：`∂⁽ʲ⁾(X^n) = C(n,j) X^(n-j)`。 -/
theorem hasse_X_pow {R : Type*} [CommSemiring R] (j n : ℕ) :
    hasse j (X ^ n) = C (Nat.choose n j : R) * X ^ (n - j) := by
  ext m
  rw [coeff_hasse, coeff_C_mul_X_pow, coeff_X_pow]
  split_ifs with h1 h2
  · rw [h1, mul_one]
  · exact absurd (by omega : m = n - j) h2
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < j), Nat.cast_zero]
    simp
  · simp

/-- 特征 `q` 下 `∂⁽¹⁾(X^q) = 0`（`q` 为特征倍数即可，含 `p` 的幂）。 -/
theorem hasse_one_X_pow_char {K : Type*} [Field K] (q : ℕ) [CharP K q] (hq : 1 ≤ q) :
    hasse (R := K) 1 (X ^ q) = 0 := by
  rw [hasse_X_pow]
  rcases q with _| q
  · omega
  · rw [Nat.choose_one_right, CharP.cast_eq_zero, C_0, zero_mul]

/-- `∂⁽ᵖ⁾(X^p) = 1`：Hasse 导数在此处非零，普通导子为零。 -/
theorem hasse_p_X_pow {K : Type*} [Field K] (p : ℕ) :
    hasse (R := K) p (X ^ p) = 1 := by
  rw [hasse_X_pow, Nat.choose_self, Nat.sub_self]
  simp

/-- 素特征 `p` 下，`0 < j < p` 时 `∂⁽ʲ⁾(X^p) = 0`（因 `p ∣ C(p,j)`）。 -/
theorem hasse_X_pow_char_eq_zero {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (j : ℕ) (hj0 : j ≠ 0) (hjp : j < p) :
    hasse (R := K) j (X ^ p) = 0 := by
  rw [hasse_X_pow]
  obtain ⟨d, hd⟩ := Nat.Prime.dvd_choose_self Fact.out hj0 hjp
  rw [hd, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, C_0, zero_mul]

end Positive
end FormalDerivativeSchanuel
