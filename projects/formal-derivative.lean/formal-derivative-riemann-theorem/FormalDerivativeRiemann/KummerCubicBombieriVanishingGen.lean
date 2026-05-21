import FormalDerivativeRiemann.KummerCubicBombieriExistenceGen
import Mathlib.Algebra.CharP.Lemmas

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# `y³ = D(x)` 辅助函数在全部曲线点消失：任意次数（逻辑块 S27）

把 S8b-3d3c 的消失定理从 `deg D = 4` 推广到任意 `deg D = d`：

对每个 `F`-点 `(x,y)`（`y³ = D(x)`）：

`(eval W)^{p^j} = eval(δ(b) − δ(b'))`（Freshman's dream
`(a−b)^{p^j} = a^{p^j} − b^{p^j}`、和幂恒等式与 `p^{E+j} = #F` 的 Frobenius 不动性）。

若 `deltaGen b = deltaGen b'`，则 `(eval W)^{p^j} = 0`，故 `eval W = 0`。
-/

namespace FormalDerivativeRiemann

open Polynomial Finset
open scoped BigOperators

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

namespace CFunc3

variable {D : F[X]}

/-- 求值对零。 -/
theorem eval_zero_gen (x y : F) : eval (0 : CFunc3 D) x y = 0 := by
  simp [eval]

/-- 求值对减法。 -/
theorem eval_sub_gen (u v : CFunc3 D) (x y : F) :
    eval (u - v) x y = eval u x y - eval v x y := by
  have hA : (u - v).A = u.A - v.A := rfl
  have hB : (u - v).B = u.B - v.B := rfl
  have hC : (u - v).C = u.C - v.C := rfl
  simp only [eval, hA, hB, hC, Polynomial.eval_sub]
  ring

/-- 求值对有限和。 -/
theorem eval_sum_gen {ι : Type*} (s : Finset ι) (f : ι → CFunc3 D) (x y : F) :
    eval (∑ i ∈ s, f i) x y = ∑ i ∈ s, eval (f i) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eval_zero_gen]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change eval (add (f a) (∑ i ∈ s, f i)) x y
        = eval (f a) x y + ∑ i ∈ s, eval (f i) x y
      rw [eval_add, ih]

/-- `WofGen` 的逐点和式。 -/
theorem eval_WofGen (p : ℕ) [Fact p.Prime] [CharP F p] {d E m : ℕ}
    (hEp : 0 < p ^ E) (h3E : 3 ∣ p ^ E - 1) (c : Fin m → CFunc3 D) (x y : F)
    (hy : y ^ 3 = D.eval x) :
    eval (WofGen p d E m c) x y
      = ∑ i : Fin m, eval (c i) x y * (eval (smono3Gen (D := D) d (i : ℕ)) x y) ^ (p ^ E) := by
  rw [WofGen, eval_sum_gen]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [eval_mul _ _ x y hy, eval_powFrob p hEp h3E _ x y hy]

/-- `deltaGen` 的逐点和式。 -/
theorem eval_deltaGen (p : ℕ) [Fact p.Prime] [CharP F p] {d j n m : ℕ} (hjp : 0 < p ^ j)
    (h3j : 3 ∣ p ^ j - 1) (b : Fin m → Param3Gen F d n) (x y : F)
    (hy : y ^ 3 = D.eval x) :
    eval (deltaGen (D := D) p d j n m b) x y
      = ∑ i : Fin m,
          (eval ((b i).toCFunc D) x y) ^ (p ^ j)
            * eval (smono3Gen (D := D) d (i : ℕ)) x y := by
  rw [deltaGen, eval_sum_gen]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [eval_mul _ _ x y hy, eval_powFrob p hjp h3j _ x y hy]

/-- **关键恒等式（任意 `d`）**：`p^{E+j} = #F` 时
`(eval W)^{p^j} = eval(δ(b) − δ(b'))`。 -/
theorem eval_WofGen_pow_eq (p : ℕ) [Fact p.Prime] [CharP F p] {d E j n m : ℕ}
    (hEp : 0 < p ^ E) (hjp : 0 < p ^ j) (h3E : 3 ∣ p ^ E - 1) (h3j : 3 ∣ p ^ j - 1)
    (hcard : Fintype.card F = p ^ (E + j))
    (c : Fin m → CFunc3 D) {b b' : Fin m → Param3Gen F d n}
    (hc : ∀ i, c i = (b i).toCFunc D - (b' i).toCFunc D)
    (x y : F) (hy : y ^ 3 = D.eval x) :
    (eval (WofGen p d E m c) x y) ^ (p ^ j)
      = eval (deltaGen (D := D) p d j n m b - deltaGen p d j n m b') x y := by
  rw [eval_WofGen p hEp h3E c x y hy]
  rw [sum_pow_char_pow]
  have hterm : ∀ i : Fin m,
      (eval (c i) x y * (eval (smono3Gen (D := D) d (i : ℕ)) x y) ^ (p ^ E)) ^ (p ^ j)
        = (eval (c i) x y) ^ (p ^ j) * eval (smono3Gen (D := D) d (i : ℕ)) x y := by
    intro i
    rw [mul_pow, ← pow_mul, ← pow_add, ← hcard, FiniteField.pow_card]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [eval_sub_gen, eval_deltaGen p hjp h3j b x y hy,
    eval_deltaGen p hjp h3j b' x y hy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [hc i, eval_sub_gen, sub_pow_char_pow, sub_mul]

/-- **消失定理（任意 `d`）**：`deltaGen b = deltaGen b'` 时 `W` 在全部曲线点上取零。 -/
theorem eval_WofGen_eq_zero_of_deltaGen_eq (p : ℕ) [Fact p.Prime] [CharP F p]
    {d E j n m : ℕ}
    (hEp : 0 < p ^ E) (hjp : 0 < p ^ j) (h3E : 3 ∣ p ^ E - 1) (h3j : 3 ∣ p ^ j - 1)
    (hcard : Fintype.card F = p ^ (E + j))
    {c : Fin m → CFunc3 D} {b b' : Fin m → Param3Gen F d n}
    (hc : ∀ i, c i = (b i).toCFunc D - (b' i).toCFunc D)
    (hdelta : deltaGen (D := D) p d j n m b = deltaGen p d j n m b')
    (x y : F) (hy : y ^ 3 = D.eval x) :
    eval (WofGen p d E m c) x y = 0 := by
  have h := eval_WofGen_pow_eq (D := D) p hEp hjp h3E h3j hcard c hc x y hy
  rw [hdelta, sub_self, eval_zero_gen] at h
  exact eq_zero_of_pow_eq_zero h

end CFunc3

end FormalDerivativeRiemann
