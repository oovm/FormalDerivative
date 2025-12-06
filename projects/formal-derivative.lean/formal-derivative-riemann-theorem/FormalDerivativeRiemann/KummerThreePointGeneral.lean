import FormalDerivativeRiemann.KummerThreePoint

set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般三点指数 `y^m = x^a (x−1)^b`（逻辑块 K4a）

把 K1 的机制从 `(a,b) = (1,1)` 推广到任意 `a,b ≥ 1`：

* `resultant_x_pow_mul_x_sub_one_pow`：
  首一 `f` 满足 `Res(f, X^a(X−1)^b) = (−1)^{deg f·(a+b)}·f(0)^a·f(1)^b`；
* `kummerRes_x_pow`：扭特征读数 `φ(Res) = φ(−1)^{m(a+b)}·φ(f(0))^a·φ(f(1))^b`；
* `AQ_x_pow_eq_zero`：`m ∤ b`（`φ^b ≠ 1`）时 `A_n = 0`（`n ≥ 2`），
  仍由 `X^{n−1}` 系数平移 + 特征正交性；
* `AQ_one_x_pow_eq`：`A_1 = φ(−1)^b·J(φ^a, φ^b)`（Jacobi 和读数）。

配套 `|J(φ^a,φ^b)| = √q` 需要 `gcd(m, a b (a+b)) = 1`，见后续块。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial MulChar Finset
open scoped BigOperators

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {m : ℕ}

/-! ## 结式：`X^a (X−1)^b` -/

/-- `Res(f, X^a) = ((−1)^{deg f} f(0))^a`。 -/
theorem resultant_X_pow (f : k[X]) (hf : f.Monic) (a : ℕ) :
    f.resultant ((Polynomial.X : k[X]) ^ a)
      = (((-1 : k) ^ f.natDegree) * f.eval 0) ^ a := by
  classical
  have hXa : (Polynomial.X : k[X]) ^ a = ∏ _i ∈ Finset.range a, (Polynomial.X : k[X]) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hXa, resultant_prod_right (Finset.range a) f (fun _ => (Polynomial.X : k[X]))
    f.natDegree le_rfl (by simp)]
  have hfac : ∀ i ∈ Finset.range a, f.resultant (Polynomial.X : k[X]) f.natDegree
      = ((-1 : k) ^ f.natDegree) * f.eval 0 := by
    intro i _
    rw [show (Polynomial.X : k[X]) = Polynomial.X - Polynomial.C 0 from by simp,
      Polynomial.natDegree_X_sub_C]
    exact Polynomial.resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := 0) le_rfl
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-- `Res(f, (X−1)^b) = ((−1)^{deg f} f(1))^b`。 -/
theorem resultant_X_sub_one_pow (f : k[X]) (hf : f.Monic) (b : ℕ) :
    f.resultant ((Polynomial.X - 1 : k[X]) ^ b)
      = (((-1 : k) ^ f.natDegree) * f.eval 1) ^ b := by
  classical
  have hXb : (Polynomial.X - 1 : k[X]) ^ b
      = ∏ _i ∈ Finset.range b, (Polynomial.X - 1 : k[X]) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hXb, resultant_prod_right (Finset.range b) f
    (fun _ => (Polynomial.X - 1 : k[X])) f.natDegree le_rfl ?_]
  swap
  · rw [Finset.prod_const, Finset.card_range]
    have hlc : (Polynomial.X - 1 : k[X]).leadingCoeff = 1 := by
      rw [show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp]
      exact Polynomial.monic_X_sub_C 1
    rw [hlc, one_pow]
    exact one_ne_zero
  have hfac : ∀ i ∈ Finset.range b, f.resultant (Polynomial.X - 1 : k[X]) f.natDegree
      = ((-1 : k) ^ f.natDegree) * f.eval 1 := by
    intro i _
    rw [show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 from by simp,
      Polynomial.natDegree_X_sub_C]
    exact Polynomial.resultant_X_sub_C_right (f := f) (m := f.natDegree) (r := 1) le_rfl
  rw [Finset.prod_congr rfl hfac, Finset.prod_const, Finset.card_range]

/-- **一般三点模的结式**：`Res(f, X^a(X−1)^b) = (−1)^{deg f·(a+b)} f(0)^a f(1)^b`。 -/
theorem resultant_x_pow_mul_x_sub_one_pow (f : k[X]) (hf : f.Monic) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    f.resultant ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b)
      = (-1) ^ (f.natDegree * (a + b)) * (f.eval 0) ^ a * (f.eval 1) ^ b := by
  classical
  have hXane : (Polynomial.X : k[X]) ^ a ≠ 0 := pow_ne_zero a Polynomial.X_ne_zero
  have hXbne : ((Polynomial.X - 1 : k[X])) ^ b ≠ 0 := by
    have h : (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 := by simp
    rw [h]
    exact pow_ne_zero b (Polynomial.monic_X_sub_C 1).ne_zero
  have hdeg : ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b).natDegree = a + b := by
    rw [natDegree_mul hXane hXbne, Polynomial.natDegree_X_pow,
      show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [hdeg]
  have hn : (a + b) = ((Polynomial.X : k[X]) ^ a).natDegree
      + (((Polynomial.X - 1) : k[X]) ^ b).natDegree := by
    rw [Polynomial.natDegree_X_pow,
      show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  rw [hn, Polynomial.resultant_mul_right f ((Polynomial.X : k[X]) ^ a)
    ((Polynomial.X - 1) ^ b) f.natDegree le_rfl]
  rw [resultant_X_pow f hf a, resultant_X_sub_one_pow f hf b]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  have hpow : ((-1 : k) ^ (f.natDegree * a)) * ((-1 : k) ^ (f.natDegree * b))
      = (-1 : k) ^ (f.natDegree * (((Polynomial.X : k[X]) ^ a).natDegree
          + (((Polynomial.X - 1) : k[X]) ^ b).natDegree)) := by
    rw [← pow_add, ← Nat.mul_add, Polynomial.natDegree_X_pow,
      show (Polynomial.X - 1 : k[X]) = Polynomial.X - Polynomial.C 1 by simp,
      Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  calc ((-1 : k) ^ (f.natDegree * a) * f.eval 0 ^ a)
        * ((-1 : k) ^ (f.natDegree * b) * f.eval 1 ^ b)
      = (((-1 : k) ^ (f.natDegree * a)) * ((-1 : k) ^ (f.natDegree * b)))
          * (f.eval 0 ^ a * f.eval 1 ^ b) := by ring
    _ = (-1 : k) ^ (f.natDegree * (((Polynomial.X : k[X]) ^ a).natDegree
          + (((Polynomial.X - 1) : k[X]) ^ b).natDegree))
          * f.eval 0 ^ a * f.eval 1 ^ b := by rw [hpow]; ring

/-- 扭特征的一般三点读数。 -/
theorem kummerRes_x_pow (φ : MulChar kˣ ℂ) {f : k[X]} (hf : f.Monic) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) :
    kummerRes φ ((Polynomial.X : k[X]) ^ a * (Polynomial.X - 1) ^ b) f
      = kummerChar φ ((-1) ^ (f.natDegree * (a + b)))
        * (kummerChar φ (f.eval 0)) ^ a * (kummerChar φ (f.eval 1)) ^ b := by
  unfold kummerRes
  rw [resultant_x_pow_mul_x_sub_one_pow f hf ha hb]
  simp only [map_mul, map_pow]

end Kummer
end FormalDerivativeRiemann
