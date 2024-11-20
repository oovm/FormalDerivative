import FormalDerivativeFermat.Comparison.IntegerBudget
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

/-!
# 小根基族的配平代价下界

对三个互异素数 `p, q, ℓ` 与正指数 `r, s, k`，设

`a = p^r`，`b = q^s`，`c = ℓ^k = a + b`。

记 `u = w(p)`、`v = w(q)`。本文件证明：

* 任何配平权重都满足 `ℓ^(k-1) ∣ (s p v − r q u)`；
* `W_w(a,b) ≠ 0 ↔ s p v − r q u ≠ 0`；
* 因而任何配平且非退化的权重满足
  `ℓ^(k-1) ≤ max(p,q) · (M_w(a) + M_w(b))`。

验收实例为 `3 + 125 = 128`。
-/

open scoped BigOperators
open UniqueFactorizationMonoid

namespace FormalDerivative

/-- 素幂的权重规模：`M(p^r) = r·|w(p)|`。 -/
lemma weightedLogSize_prime_pow (w : ℕ → ℤ) {p r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    weightedLogSize w (p ^ r) = r * (w p).natAbs := by
  unfold weightedLogSize
  rw [Nat.primeFactors_pow p (Nat.ne_of_gt hr), hp.primeFactors, Finset.sum_singleton]
  simp [hp.factorization_pow]

/-- 配平权重在三素数族上给出线性整除：`ℓ^(k-1) ∣ s p v − r q u`。 -/
theorem balanced_dvd_linear_form
    {p q l r s k : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hql : q ≠ l) (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (hab : p ^ r + q ^ s = l ^ k)
    (w : ℕ → ℤ)
    (hbal : weightedArithmeticDerivative w ⟨l ^ k, pow_ne_zero k hl.ne_zero⟩ =
      weightedArithmeticDerivative w ⟨p ^ r, pow_ne_zero r hp.ne_zero⟩ +
        weightedArithmeticDerivative w ⟨q ^ s, pow_ne_zero s hq.ne_zero⟩) :
    ((l : ℤ) ^ (k - 1)) ∣
      ((s : ℤ) * (p : ℤ) * w q - (r : ℤ) * (q : ℤ) * w p) := by
  have hDa := weightedArithmeticDerivative_prime_pow w hp hr
  have hDb := weightedArithmeticDerivative_prime_pow w hq hs
  have hDc := weightedArithmeticDerivative_prime_pow w hl hk
  have hbal' : (k : ℤ) * (l : ℤ) ^ (k - 1) * w l =
      (r : ℤ) * (p : ℤ) ^ (r - 1) * w p +
        (s : ℤ) * (q : ℤ) ^ (s - 1) * w q := by
    rw [hDc, hDa, hDb] at hbal
    exact hbal
  set X : ℤ := (s : ℤ) * (p : ℤ) * w q - (r : ℤ) * (q : ℤ) * w p with hX
  have hpr : (p : ℤ) ^ r = (p : ℤ) ^ (r - 1) * (p : ℤ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add, pow_one]
  have hqs : (q : ℤ) ^ s = (q : ℤ) ^ (s - 1) * (q : ℤ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_add, pow_one]
  have hlk : (l : ℤ) ^ k = (p : ℤ) ^ r + (q : ℤ) ^ s := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, hab]
  have hXid : (q : ℤ) ^ s * X =
      (p : ℤ) * (q : ℤ) * ((k : ℤ) * (l : ℤ) ^ (k - 1) * w l) -
        (r : ℤ) * (q : ℤ) * w p * (l : ℤ) ^ k := by
    rw [hX, hlk, hbal']
    rw [hpr, hqs]
    ring
  have hLdvd : ((l : ℤ) ^ (k - 1)) ∣ (q : ℤ) ^ s * X := by
    rw [hXid]
    apply dvd_sub
    · refine ⟨(k : ℤ) * w l * (p : ℤ) * (q : ℤ), ?_⟩
      ring
    · have hlk' : (l : ℤ) ^ k = (l : ℤ) ^ (k - 1) * (l : ℤ) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_add, pow_one]
      rw [hlk']
      refine ⟨(r : ℤ) * (q : ℤ) * w p * (l : ℤ), ?_⟩
      ring
  have hcop : IsCoprime ((l : ℤ) ^ (k - 1)) ((q : ℤ) ^ s) := by
    have h : Nat.Coprime (q ^ s) (l ^ (k - 1)) :=
      ((Nat.coprime_primes hq hl).mpr hql).pow s (k - 1)
    simpa using h.isCoprime.symm
  exact hcop.dvd_of_dvd_mul_left hLdvd

/-- Wronskian 在三素数族上的显式分解。 -/
theorem wronskian_eq_small_factor
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : 0 < r) (hs : 0 < s)
    (w : ℕ → ℤ) :
    (p ^ r : ℤ) * weightedArithmeticDerivative w ⟨q ^ s, pow_ne_zero s hq.ne_zero⟩ -
        (q ^ s : ℤ) * weightedArithmeticDerivative w ⟨p ^ r, pow_ne_zero r hp.ne_zero⟩ =
      (p : ℤ) ^ (r - 1) * (q : ℤ) ^ (s - 1) *
        ((s : ℤ) * (p : ℤ) * w q - (r : ℤ) * (q : ℤ) * w p) := by
  have hDa := weightedArithmeticDerivative_prime_pow w hp hr
  have hDb := weightedArithmeticDerivative_prime_pow w hq hs
  rw [hDa, hDb]
  push_cast
  have hpr : (p : ℤ) ^ r = (p : ℤ) ^ (r - 1) * (p : ℤ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add, pow_one]
  have hqs : (q : ℤ) ^ s = (q : ℤ) ^ (s - 1) * (q : ℤ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_add, pow_one]
  rw [hpr, hqs]
  ring

/-- 非退化等价于线性式 `s p v − r q u` 非零。 -/
theorem wronskian_ne_zero_iff_linear_form
    {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : 0 < r) (hs : 0 < s)
    (w : ℕ → ℤ) :
    ((p ^ r : ℤ) * weightedArithmeticDerivative w ⟨q ^ s, pow_ne_zero s hq.ne_zero⟩ -
        (q ^ s : ℤ) * weightedArithmeticDerivative w ⟨p ^ r, pow_ne_zero r hp.ne_zero⟩ ≠ 0) ↔
      ((s : ℤ) * (p : ℤ) * w q - (r : ℤ) * (q : ℤ) * w p) ≠ 0 := by
  have hcoef : (p : ℤ) ^ (r - 1) * (q : ℤ) ^ (s - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne_zero))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq.ne_zero))
  constructor
  · intro hW hX
    apply hW
    rw [wronskian_eq_small_factor hp hq hr hs w, hX, mul_zero]
  · intro hX hW
    apply hX
    have h := wronskian_eq_small_factor hp hq hr hs w
    rw [h] at hW
    exact (mul_eq_zero.mp hW).resolve_left hcoef

/-- 小根基族上的强制成本下界。 -/
theorem small_radical_cost_lower_bound
    {p q l r s k : ℕ} (hp : p.Prime) (hq : q.Prime) (hl : l.Prime)
    (hql : q ≠ l) (hr : 0 < r) (hs : 0 < s) (hk : 0 < k)
    (hab : p ^ r + q ^ s = l ^ k)
    (w : ℕ → ℤ)
    (hbal : weightedArithmeticDerivative w ⟨l ^ k, pow_ne_zero k hl.ne_zero⟩ =
      weightedArithmeticDerivative w ⟨p ^ r, pow_ne_zero r hp.ne_zero⟩ +
        weightedArithmeticDerivative w ⟨q ^ s, pow_ne_zero s hq.ne_zero⟩)
    (hW : (p ^ r : ℤ) * weightedArithmeticDerivative w ⟨q ^ s, pow_ne_zero s hq.ne_zero⟩ -
        (q ^ s : ℤ) * weightedArithmeticDerivative w ⟨p ^ r, pow_ne_zero r hp.ne_zero⟩ ≠ 0) :
    l ^ (k - 1) ≤ max p q *
      (weightedLogSize w (p ^ r) + weightedLogSize w (q ^ s)) := by
  set X : ℤ := (s : ℤ) * (p : ℤ) * w q - (r : ℤ) * (q : ℤ) * w p with hX
  have hdvd : ((l ^ (k - 1) : ℕ) : ℤ) ∣ X := by
    simpa [hX] using balanced_dvd_linear_form hp hq hl hql hr hs hk hab w hbal
  have hXne : X ≠ 0 := by
    intro hX0
    apply hW
    rw [wronskian_eq_small_factor hp hq hr hs w]
    rw [hX] at hX0
    rw [hX0, mul_zero]
  have hLle : l ^ (k - 1) ≤ X.natAbs := natCast_dvd_le_natAbs hdvd hXne
  have hXbound : X.natAbs ≤ max p q * (r * (w p).natAbs + s * (w q).natAbs) := by
    have h1 : X.natAbs ≤
        ((s : ℤ) * (p : ℤ) * w q).natAbs + ((r : ℤ) * (q : ℤ) * w p).natAbs := by
      rw [hX]
      exact Int.natAbs_sub_le _ _
    have h2 : ((s : ℤ) * (p : ℤ) * w q).natAbs = s * p * (w q).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have h3 : ((r : ℤ) * (q : ℤ) * w p).natAbs = r * q * (w p).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    rw [h2, h3] at h1
    calc X.natAbs ≤ s * p * (w q).natAbs + r * q * (w p).natAbs := h1
      _ ≤ s * max p q * (w q).natAbs + r * max p q * (w p).natAbs := by
          apply Nat.add_le_add
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s (Nat.le_max_left _ _))
          · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left r (Nat.le_max_right _ _))
      _ = max p q * (r * (w p).natAbs + s * (w q).natAbs) := by ring
  have hcost : weightedLogSize w (p ^ r) + weightedLogSize w (q ^ s) =
      r * (w p).natAbs + s * (w q).natAbs := by
    rw [weightedLogSize_prime_pow w hp hr, weightedLogSize_prime_pow w hq hs]
  calc l ^ (k - 1) ≤ X.natAbs := hLle
    _ ≤ max p q * (r * (w p).natAbs + s * (w q).natAbs) := hXbound
    _ = max p q * (weightedLogSize w (p ^ r) + weightedLogSize w (q ^ s)) := by rw [hcost]

/-- `3 + 125 = 128` 的一般下界：任何配平非退化权重的成本至少为 `13`。 -/
theorem example_3_125_128_bound
    (w : ℕ → ℤ)
    (hbal : weightedArithmeticDerivative w ⟨128, by norm_num⟩ =
      weightedArithmeticDerivative w ⟨3, by norm_num⟩ +
        weightedArithmeticDerivative w ⟨125, by norm_num⟩)
    (hW : (3 : ℤ) * weightedArithmeticDerivative w ⟨125, by norm_num⟩ -
        (125 : ℤ) * weightedArithmeticDerivative w ⟨3, by norm_num⟩ ≠ 0) :
    13 ≤ weightedLogSize w 3 + weightedLogSize w 125 := by
  have h := small_radical_cost_lower_bound (p := 3) (q := 5) (l := 2) (r := 1) (s := 3) (k := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hbal hW
  norm_num at h
  omega

/-- `3 + 125 = 128` 的见证权重：`w(3) = -2, w(5) = 6, w(2) = 1`。 -/
def witness128 : ℕ → ℤ :=
  fun r => if r = 3 then -2 else if r = 5 then 6 else if r = 2 then 1 else 0

lemma witness128_three : witness128 3 = -2 := by simp [witness128]
lemma witness128_five : witness128 5 = 6 := by simp [witness128]
lemma witness128_two : witness128 2 = 1 := by simp [witness128]

lemma witness128_D3 :
    weightedArithmeticDerivative witness128 ⟨3, by norm_num⟩ = -2 := by
  have h := weightedArithmeticDerivative_prime_pow witness128 (p := 3) (k := 1)
    (by norm_num) (by norm_num)
  rw [witness128_three] at h
  norm_num at h
  simpa using h

lemma witness128_D125 :
    weightedArithmeticDerivative witness128 ⟨125, by norm_num⟩ = 450 := by
  have h := weightedArithmeticDerivative_prime_pow witness128 (p := 5) (k := 3)
    (by norm_num) (by norm_num)
  rw [witness128_five] at h
  norm_num at h
  simpa using h

lemma witness128_D128 :
    weightedArithmeticDerivative witness128 ⟨128, by norm_num⟩ = 448 := by
  have h := weightedArithmeticDerivative_prime_pow witness128 (p := 2) (k := 7)
    Nat.prime_two (by norm_num)
  rw [witness128_two] at h
  norm_num at h
  simpa using h

lemma witness128_balanced :
    weightedArithmeticDerivative witness128 ⟨128, by norm_num⟩ =
      weightedArithmeticDerivative witness128 ⟨3, by norm_num⟩ +
        weightedArithmeticDerivative witness128 ⟨125, by norm_num⟩ := by
  rw [witness128_D128, witness128_D3, witness128_D125]
  norm_num

lemma witness128_wronskian :
    (3 : ℤ) * weightedArithmeticDerivative witness128 ⟨125, by norm_num⟩ -
      (125 : ℤ) * weightedArithmeticDerivative witness128 ⟨3, by norm_num⟩ = 1600 := by
  rw [witness128_D125, witness128_D3]
  norm_num

lemma witness128_linear_form : 9 * witness128 5 - 5 * witness128 3 = (64 : ℤ) := by
  rw [witness128_five, witness128_three]
  norm_num

lemma witness128_M3 : weightedLogSize witness128 3 = 2 := by
  rw [weightedLogSize_prime witness128 (by norm_num : Nat.Prime 3), witness128_three]
  norm_num

lemma witness128_M125 : weightedLogSize witness128 125 = 18 := by
  have h := weightedLogSize_prime_pow witness128 (p := 5) (r := 3)
    (by norm_num) (by norm_num)
  rw [witness128_five] at h
  norm_num at h
  simpa using h

lemma witness128_cost : weightedLogSize witness128 3 + weightedLogSize witness128 125 = 20 := by
  rw [witness128_M3, witness128_M125]

/-- `3 + 125 = 128` 的验收：配平、非退化、整除、成本 `20` 与下界 `13`。 -/
theorem example_3_125_128 :
    weightedArithmeticDerivative witness128 ⟨128, by norm_num⟩ =
      weightedArithmeticDerivative witness128 ⟨3, by norm_num⟩ +
        weightedArithmeticDerivative witness128 ⟨125, by norm_num⟩ ∧
    (3 : ℤ) * weightedArithmeticDerivative witness128 ⟨125, by norm_num⟩ -
      (125 : ℤ) * weightedArithmeticDerivative witness128 ⟨3, by norm_num⟩ ≠ 0 ∧
    (64 : ℤ) ∣ (9 * witness128 5 - 5 * witness128 3) ∧
    9 * witness128 5 - 5 * witness128 3 = 64 ∧
    weightedLogSize witness128 3 + weightedLogSize witness128 125 = 20 ∧
    13 ≤ weightedLogSize witness128 3 + weightedLogSize witness128 125 := by
  refine ⟨witness128_balanced, ?_, ?_, witness128_linear_form, witness128_cost, ?_⟩
  · rw [witness128_wronskian]
    norm_num
  · rw [witness128_linear_form]
  · rw [witness128_cost]
    norm_num

end FormalDerivative

