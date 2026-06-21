import FormalDerivativeRiemann.KummerWFrobGen
import Mathlib.Algebra.CharP.Lemmas

set_option maxHeartbeats 5000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 辅助函数的点态 Frobenius 恒等式与消失（逻辑块 S73）

定义 `W(c)=Σ c_i·s_i^{(e)}` 与 `δ_f(c)=Σ c_i^{(f)}·s_i`，其中
`s_i=y^{j_i}X^{a_i}`、`e=p^E`、`f=p^j`。当 `#F=p^{E+j}` 时，
对每个曲线点 `(x,y)` 有 `s_i(x,y)^{ef}=s_i(x,y)`，故

`W(c)(x,y)^f=δ_f(c)(x,y)`。

若 `δ_f(c)=0`，则 `W(c)(x,y)=0`。对 `c_i=b_i-b'_i`，
Frobenius 的差幂公式把 `δ_f(c)` 化为 `δ_f(b)-δ_f(b')`；
因此参数碰撞 `δ_f(b)=δ_f(b')` 就给出全部曲线点消失。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- 分量减法。 -/
noncomputable instance instSubCFuncM {m : ℕ} {D : F[X]} : Sub (CFuncM m D) :=
  ⟨fun u v => ⟨fun j => u.A j - v.A j⟩⟩

@[simp] theorem CFuncM.sub_A {m : ℕ} {D : F[X]} (u v : CFuncM m D) (j : Fin m) :
    (u - v).A j = u.A j - v.A j := rfl

/-- 辅助函数 `W` 的各列。 -/
noncomputable def WofM {m : ℕ} (D : F[X]) (e q : ℕ) {ι : Type*}
    (s : Finset ι) (c : ι → CFuncM m D) (j : ι → Fin m) (a : ι → ℕ) :
    CFuncM m D where
  A r := WofMColumn D e q s c j a r

/-- 碰撞编码 `δ_f(c)`：`Σ c_i^{(f)}s_i`。 -/
noncomputable def deltaM {m : ℕ} (D : F[X]) (f : ℕ) {ι : Type*}
    (s : Finset ι) (c : ι → CFuncM m D) (j : ι → Fin m) (a : ι → ℕ) :
    CFuncM m D where
  A r := ∑ i ∈ s, mulMColumn m D (frobM D f (c i)).A
    (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)).A r

/-- 零函数的点态读数为零。 -/
theorem cfuncMEval_zero {m : ℕ} {D : F[X]} (x y : F) :
    cfuncMEval (0 : CFuncM m D) x y = 0 := by
  simp [cfuncMEval, CFuncM.zero_A]

/-- 减法函数的点态读数。 -/
theorem cfuncMEval_sub {m : ℕ} {D : F[X]} (u v : CFuncM m D) (x y : F) :
    cfuncMEval (u - v) x y = cfuncMEval u x y - cfuncMEval v x y := by
  simp only [cfuncMEval, CFuncM.sub_A, Polynomial.eval_sub]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- 给定一族分量函数，其逐列和的点态读数等于点态读数之和。 -/
theorem cfuncMEval_columnSum {m : ℕ} {D : F[X]} {ι : Type*}
    (s : Finset ι) (u : ι → CFuncM m D) (x y : F) :
    cfuncMEval (⟨fun r => ∑ i ∈ s, (u i).A r⟩ : CFuncM m D) x y
      = ∑ i ∈ s, cfuncMEval (u i) x y := by
  classical
  simp only [cfuncMEval, Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- 单项式 `X^a y^j` 的点态读数。 -/
theorem cfuncMEval_single_X_pow {m : ℕ} {D : F[X]} (j : Fin m) (a : ℕ)
    (x y : F) :
    cfuncMEval (cfuncMSingle (D := D) j (Polynomial.X ^ a)) x y
      = x ^ a * y ^ j.val := by
  classical
  unfold cfuncMEval
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    rw [cfuncMSingle_A_ne j k (Polynomial.X ^ a) hkj,
      Polynomial.eval_zero, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ j) hnot

/-- `W` 的逐点和式。 -/
theorem cfuncMEval_WofM {m e q p E : ℕ} [Fact p.Prime] [CharP F p]
    (hm : 0 < m) (he : e = m * q + 1) (hE : e = p ^ E)
    {D : F[X]} {ι : Type*}
    (s : Finset ι) (c : ι → CFuncM m D) (j : ι → Fin m) (a : ι → ℕ)
    {x y : F} (hy : y ^ m = D.eval x) :
    cfuncMEval (WofM D e q s c j a) x y
      = ∑ i ∈ s, cfuncMEval (c i) x y
          * (cfuncMEval (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)) x y) ^ e := by
  classical
  let v : ι → CFuncM m D := fun i =>
    mulM m D (c i) (frobM D e (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)))
  have hW : WofM D e q s c j a = ⟨fun r => ∑ i ∈ s, (v i).A r⟩ := by
    apply CFuncM.ext
    intro r
    exact WofMColumn_eq_frobM hm he s c j a r
  rw [hW, cfuncMEval_columnSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cfuncMEval_mulM hm D (c i)
    (frobM D e (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i))) hy,
    cfuncMEval_frobM hm he hE
      (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)) hy]

/-- `δ_f` 的逐点和式。 -/
theorem cfuncMEval_deltaM {m f q' p j : ℕ} [Fact p.Prime] [CharP F p]
    (hm : 0 < m) (hf : f = m * q' + 1) (hfprime : f = p ^ j)
    {D : F[X]} {ι : Type*}
    (s : Finset ι) (c : ι → CFuncM m D) (j : ι → Fin m) (a : ι → ℕ)
    {x y : F} (hy : y ^ m = D.eval x) :
    cfuncMEval (deltaM D f s c j a) x y
      = ∑ i ∈ s, (cfuncMEval (c i) x y) ^ f
          * cfuncMEval (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)) x y := by
  classical
  let v : ι → CFuncM m D := fun i =>
    mulM m D (frobM D f (c i))
      (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i))
  have hδ : deltaM D f s c j a = ⟨fun r => ∑ i ∈ s, (v i).A r⟩ := rfl
  rw [hδ, cfuncMEval_columnSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [cfuncMEval_mulM hm D (frobM D f (c i))
    (cfuncMSingle (D := D) (j i) (Polynomial.X ^ a i)) hy,
    cfuncMEval_frobM hm hf hfprime (c i) hy]

section Frobenius

variable {p E j q' : ℕ} [Fact p.Prime] [CharP F p]

/-- **关键 Frobenius 恒等式**：`#F=p^(E+j)` 时
`W(c)(x,y)^(p^j)=δ_{p^j}(c)(x,y)`。 -/
theorem cfuncMEval_WofM_pow_eq {m e q q' : ℕ} (hm : 0 < m)
    (he : e = m * q + 1) (hj : p ^ j = m * q' + 1)
    (hE : e = p ^ E) (hcard : Fintype.card F = p ^ (E + j))
    {D : F[X]} {ι : Type*} (s : Finset ι) (c : ι → CFuncM m D)
    (jdx : ι → Fin m) (a : ι → ℕ) {x y : F} (hy : y ^ m = D.eval x) :
    (cfuncMEval (WofM D e q s c jdx a) x y) ^ (p ^ j)
      = cfuncMEval (deltaM D (p ^ j) s c jdx a) x y := by
  rw [cfuncMEval_WofM hm he hE s c jdx a hy, sum_pow_char_pow,
    cfuncMEval_deltaM hm hj (rfl : p ^ j = p ^ j) s c jdx a hy]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  have hs : (cfuncMEval (cfuncMSingle (D := D) (jdx i) (Polynomial.X ^ a i)) x y ^ e)
      ^ (p ^ j)
      = cfuncMEval (cfuncMSingle (D := D) (jdx i) (Polynomial.X ^ a i)) x y := by
    rw [← pow_mul, hE, ← pow_add, ← hcard, FiniteField.pow_card]
  rw [hs]

/-- **消失定理**：若 `δ_f(c)=0`，则 `W(c)` 在全部曲线点为零。 -/
theorem cfuncMEval_WofM_eq_zero_of_deltaM_eq_zero
    {m e q q' : ℕ} (hm : 0 < m) (he : e = m * q + 1)
    (hj : p ^ j = m * q' + 1) (hE : e = p ^ E)
    (hcard : Fintype.card F = p ^ (E + j))
    {D : F[X]} {ι : Type*} (s : Finset ι) (c : ι → CFuncM m D)
    (jdx : ι → Fin m) (a : ι → ℕ)
    (hδ : deltaM D (p ^ j) s c jdx a = 0) (x y : F) (hy : y ^ m = D.eval x) :
    cfuncMEval (WofM D e q s c jdx a) x y = 0 := by
  have h := cfuncMEval_WofM_pow_eq (j := j) hm he hj hE hcard s c jdx a hy
  rw [hδ, cfuncMEval_zero] at h
  exact eq_zero_of_pow_eq_zero h

/-- **参数碰撞的全点消失出口**：`δ_f(b)=δ_f(b')` 时，
`c_i=b_i-b'_i` 对应的 `W` 在每个曲线点为零。 -/
theorem cfuncMEval_WofM_sub_eq_zero_of_deltaM_eq
    {m e q q' : ℕ} (hm : 0 < m) (he : e = m * q + 1)
    (hj : p ^ j = m * q' + 1) (hE : e = p ^ E)
    (hcard : Fintype.card F = p ^ (E + j))
    {D : F[X]} {ι : Type*} (s : Finset ι)
    (b b' : ι → CFuncM m D) (jdx : ι → Fin m) (a : ι → ℕ)
    (hδ : deltaM D (p ^ j) s b jdx a = deltaM D (p ^ j) s b' jdx a)
    (x y : F) (hy : y ^ m = D.eval x) :
    cfuncMEval (WofM D e q s (fun i => b i - b' i) jdx a) x y = 0 := by
  let c : ι → CFuncM m D := fun i => b i - b' i
  have hpow := cfuncMEval_WofM_pow_eq (j := j) hm he hj hE hcard s c jdx a hy
  have hdelta_eval : cfuncMEval (deltaM D (p ^ j) s c jdx a) x y
      = cfuncMEval (deltaM D (p ^ j) s b jdx a) x y
        - cfuncMEval (deltaM D (p ^ j) s b' jdx a) x y := by
    rw [cfuncMEval_deltaM hm hj (rfl : p ^ j = p ^ j) s c jdx a hy,
      cfuncMEval_deltaM hm hj (rfl : p ^ j = p ^ j) s b jdx a hy,
      cfuncMEval_deltaM hm hj (rfl : p ^ j = p ^ j) s b' jdx a hy]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [c]
    rw [cfuncMEval_sub, sub_pow_char_pow, sub_mul]
  rw [hdelta_eval, hδ, sub_self] at hpow
  exact eq_zero_of_pow_eq_zero hpow

end Frobenius

end Kummer
end FormalDerivativeRiemann
