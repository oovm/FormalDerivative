import Mathlib.FieldTheory.Finite.Extension
import FormalDerivativeParity.Problems.F3TemplateIrreducible
import FormalDerivativeParity.Problems.F3WindowRuleParts

/-!
# $\mathbb F_3$ 上的 Rabin 不可约判据（接口块）

`Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime` 给出一般有限域上的
Rabin 判据。本模块把它特化到 $\mathbb F_3$，并固化两个可复用的零件：

* `dvd_pow_three_step`：若 $f\mid T^n-R$、$f\mid R^3-R'$，则 $f\mid T^{3n}-R'$，
  用于把 $T^{3^k}$ 的余式链从第 $k$ 步推到第 $k+1$ 步；
* `irreducible_of_rabin3`：若 $f$ 首一 $n$ 次、$f\mid T^{3^n}-T$，且对每个真因子
  $m\mid n$ 有 $\gcd(f,T^{3^m}-T)=1$，则 $f$ 不可约。

这两个引理把「大次数不可约性」化为若干小规模多项式恒等式，是后续
$h=3$ 与 $h=9$ 双不可约证书的通用接口（证书本身暂缓，避免大 `ring`）。
-/

namespace FormalDerivativeParity

open Polynomial

set_option maxHeartbeats 2000000

/-- 立方步进：$f\mid T^n-R$、$f\mid R^3-R'$ $\Rightarrow$ $f\mid T^{3n}-R'$。 -/
theorem dvd_pow_three_step {f R R' : (ZMod 3)[X]} {n : ℕ}
    (h : f ∣ X ^ n - R) (hstep : f ∣ R ^ 3 - R') :
    f ∣ X ^ (3 * n) - R' := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨S, hS⟩ := hstep
  have hXn : X ^ n = R + f * T := by
    rw [← hT]
    ring
  have hR3 : R ^ 3 = R' + f * S := by
    rw [← hS]
    ring
  refine ⟨(S + f ^ 2 * T ^ 3 : (ZMod 3)[X]), ?_⟩
  have hExp : (X : (ZMod 3)[X]) ^ (3 * n) = (X ^ n) ^ 3 := by
    rw [mul_comm, pow_mul]
  calc X ^ (3 * n) - R' = (X ^ n) ^ 3 - R' := by rw [hExp]
    _ = (R + f * T) ^ 3 - R' := by rw [hXn]
    _ = (R ^ 3 + (f * T) ^ 3) - R' := by rw [add_pow_three]
    _ = (R' + f * S + (f * T) ^ 3) - R' := by rw [hR3]
    _ = f * (S + f ^ 2 * T ^ 3) := by ring

/-- 首一 $\mathbb Z$ 多项式的像保持次数。 -/
theorem natDegree_map_I3 {f : ℤ[X]} (hf : f.Monic) :
    (Polynomial.map I3 f).natDegree = f.natDegree := by
  have hne : I3 f.leadingCoeff ≠ 0 := by
    rw [hf]
    exact one_ne_zero
  refine natDegree_eq_of_degree_eq_some ?_
  rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero I3 hne,
    Polynomial.degree_eq_natDegree hf.ne_zero]

/-- **$\mathbb F_3$ 上的 Rabin 判据**（$n$ 显式）：若 $f$ 的 $n$ 次、
$f\mid T^{3^n}-T$，且对每个真因子 $m\mid n$ 有 $\gcd(f,T^{3^m}-T)=1$，则 $f$ 不可约。 -/
theorem irreducible_of_rabin3 {f : (ZMod 3)[X]} {n : ℕ} (hn : f.natDegree = n) (hd : 0 < n)
    (h1 : f ∣ X ^ (3 : ℕ) ^ n - X)
    (h2 : ∀ m, m ∣ n → m ≠ n → IsCoprime f (X ^ (3 : ℕ) ^ m - X)) :
    Irreducible f := by
  have hd' : 0 < f.natDegree := by rw [hn]; exact hd
  refine (Polynomial.irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime
    (k := ZMod 3) hd').mpr ?_
  have hcard : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  constructor
  · rw [hn, hcard]
    exact h1
  · intro m hm hne
    rw [hn] at hm hne
    rw [hcard]
    exact h2 m hm hne

end FormalDerivativeParity
