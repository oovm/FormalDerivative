import FormalDerivativeRiemann.KummerNormEisensteinGen
import FormalDerivativeRiemann.KummerParamGen

set_option maxHeartbeats 4000000
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# 一般 `m` 的分量表示、曲线求值与范数消失（逻辑块 S65）

`CFuncM` 的 `m` 个分量 `A_j(X)` 对应 `u(X,Y)=Σ_j C(A_j)Y^j`。
本块建立：

* `cfuncMPoly` 的 `Y`-次数 `<m`，且表示是单射；
* 非零 `CFuncM` 在平方自由非常数 `D` 下有非零结式范数；
* 在曲线点 `y^m=D(x)` 上，若 `u(x,y)=0`，则 `normM u` 在 `x` 处为零；
* 循环卷积 `mulM` 的求值就是曲线函数乘法。

这些引理把 S64 的一般非零判据接到曲线点计数；它们本身仍不构成
一般 `m` 的辅助函数存在性或整塔平方根界。
-/

namespace FormalDerivativeRiemann
namespace Kummer

open Polynomial Finset

variable {F : Type*} [Field F]

/-- 零分量函数。 -/
noncomputable instance instZeroCFuncM {m : ℕ} {D : F[X]} : Zero (CFuncM m D) :=
  ⟨⟨0⟩⟩

@[ext] theorem CFuncM.ext {m : ℕ} {D : F[X]} {u v : CFuncM m D}
    (h : ∀ j : Fin m, u.A j = v.A j) : u = v := by
  cases u with
  | mk A =>
    cases v with
    | mk B =>
      congr
      funext j
      exact h j

@[simp] theorem CFuncM.zero_A {m : ℕ} {D : F[X]} (j : Fin m) :
    (0 : CFuncM m D).A j = 0 := rfl

/-- 把 `m` 列分量写成 `Σ_j A_j(X)Y^j`。 -/
noncomputable def cfuncMPoly {m : ℕ} {D : F[X]} (u : CFuncM m D) :
    Polynomial (F[X]) :=
  ∑ j : Fin m, Polynomial.C (u.A j) * Polynomial.X ^ (j.val)

/-- 在仿射曲线点 `(x,y)` 上读数 `Σ_j A_j(x)y^j`。 -/
noncomputable def cfuncMEval {m : ℕ} {D : F[X]} (u : CFuncM m D) (x y : F) : F :=
  ∑ j : Fin m, (u.A j).eval x * y ^ (j.val)

/-- 第 `j` 个 `Y`-系数正是 `A_j`。 -/
theorem coeff_cfuncMPoly {m : ℕ} {D : F[X]} (u : CFuncM m D) (j : Fin m) :
    (cfuncMPoly u).coeff j.val = u.A j := by
  classical
  simp only [cfuncMPoly, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : j.val ≠ k.val := by
      intro h
      exact hkj (Fin.ext h.symm)
    simp [hne]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- `cfuncMPoly` 的 `Y`-次数严格小于 `m`（包括零多项式的约定次数）。 -/
theorem natDegree_cfuncMPoly_lt {m : ℕ} (hm : 0 < m) {D : F[X]}
    (u : CFuncM m D) : (cfuncMPoly u).natDegree < m := by
  classical
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      (Polynomial.C (u.A j) * Polynomial.X ^ (j.val) : Polynomial (F[X])).natDegree
        ≤ m - 1 := by
    intro j _
    calc
      (Polynomial.C (u.A j) * Polynomial.X ^ (j.val)).natDegree
          ≤ (Polynomial.C (u.A j)).natDegree
              + (Polynomial.X ^ (j.val) : Polynomial (F[X])).natDegree :=
        Polynomial.natDegree_mul_le
      _ = j.val := by simp
      _ ≤ m - 1 := by omega
  have hsum := Polynomial.natDegree_sum_le_of_forall_le
    (s := (Finset.univ : Finset (Fin m)))
    (f := fun j : Fin m => Polynomial.C (u.A j) * Polynomial.X ^ (j.val)) hterm
  unfold cfuncMPoly
  omega

/-- 全部分量为零当且仅当 `Y`-多项式为零。 -/
theorem cfuncMPoly_eq_zero_iff {m : ℕ} {D : F[X]} (u : CFuncM m D) :
    cfuncMPoly u = 0 ↔ ∀ j : Fin m, u.A j = 0 := by
  constructor
  · intro h j
    have hj := congrArg (fun p : Polynomial (F[X]) => p.coeff j.val) h
    rw [coeff_cfuncMPoly] at hj
    exact hj
  · intro h
    simp only [cfuncMPoly, h, Polynomial.C_0, zero_mul, Finset.sum_const_zero]

/-- 非零分量函数的 `Y`-多项式非零。 -/
theorem cfuncMPoly_ne_zero {m : ℕ} {D : F[X]} {u : CFuncM m D} (hu : u ≠ 0) :
    cfuncMPoly u ≠ 0 := by
  intro h
  apply hu
  apply CFuncM.ext
  intro j
  rw [CFuncM.zero_A]
  exact (cfuncMPoly_eq_zero_iff u).mp h j

/-- **非零分量函数的范数非零**（`D` 非常数、平方自由）。 -/
theorem normM_cfuncM_ne_zero_of_squarefree
    (m : ℕ) (hm : 0 < m) {D : F[X]} (hD0 : D ≠ 0) (hDunit : ¬ IsUnit D)
    (hsf : Squarefree D) {u : CFuncM m D} (hu : u ≠ 0) :
    normM m D (cfuncMPoly u) ≠ 0 := by
  apply normM_ne_zero_of_squarefree m hm hD0 hDunit hsf
  · exact cfuncMPoly_ne_zero hu
  · exact natDegree_cfuncMPoly_lt hm u

/-- `cfuncMPoly` 在 `eval x : F[X]→F` 后就是各列的常数多项式。 -/
theorem map_cfuncMPoly_eval (m : ℕ) (D : F[X]) (u : CFuncM m D) (x : F) :
    (cfuncMPoly u).map (Polynomial.evalRingHom x)
      = ∑ j : Fin m, Polynomial.C ((u.A j).eval x) * Polynomial.X ^ (j.val) := by
  simp [cfuncMPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]

/-- `Y`-多项式映射到底点 `x` 后，在 `y` 处的求值等于 `cfuncMEval`。 -/
theorem eval_map_cfuncMPoly (m : ℕ) (D : F[X]) (u : CFuncM m D) (x y : F) :
    (((cfuncMPoly u).map (Polynomial.evalRingHom x)).eval y) = cfuncMEval u x y := by
  rw [map_cfuncMPoly_eval]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, cfuncMEval]

/-- **曲线点消失 ⇒ 范数在该底点消失**。 -/
theorem eval_normM_eq_zero_of_cfuncMEval_eq_zero
    (m : ℕ) (hm : 0 < m) (D : F[X]) (u : CFuncM m D) {x y : F}
    (hy : y ^ m = D.eval x) (hu : cfuncMEval u x y = 0) :
    (normM m D (cfuncMPoly u)).eval x = 0 := by
  rw [eval_normM]
  let f : F[X] := Polynomial.X ^ m - Polynomial.C (D.eval x)
  let g : F[X] := (cfuncMPoly u).map (Polynomial.evalRingHom x)
  have hf : f.natDegree ≤ m := by
    dsimp only [f]
    exact (natDegree_X_pow_sub_C (D.eval x)).le
  have hg : g.natDegree ≤ (cfuncMPoly u).natDegree := by
    dsimp only [g]
    exact Polynomial.natDegree_map_le
  obtain ⟨p, q, _hp, _hq, he⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg (Or.inl hm.ne')
  have hfroot : f.eval y = 0 := by
    simp [f, hy]
  have hgroot : g.eval y = 0 := by
    rw [show g.eval y = cfuncMEval u x y from eval_map_cfuncMPoly m D u x y]
    exact hu
  have heval := congrArg (fun r : F[X] => r.eval y) he
  have heval0 : f.resultant g m (cfuncMPoly u).natDegree = 0 := by
    have hz : (0 : F) = (f.resultant g m (cfuncMPoly u).natDegree) := by
      simpa only [Polynomial.eval_add, Polynomial.eval_mul, hfroot, hgroot,
        zero_mul, add_zero, Polynomial.eval_C, mul_zero] using heval
    exact hz.symm
  change f.resultant g m (cfuncMPoly u).natDegree = 0
  exact heval0

/-! ## 循环卷积的曲线求值 -/

/-- 乘积对的输出循环下标。 -/
def kummerPairIdx (m : ℕ) (hm : 0 < m) (p : Fin m × Fin m) : Fin m :=
  ⟨(p.1.val + p.2.val) % m, Nat.mod_lt _ hm⟩

/-- 滤集条件与 `kummerPairIdx` 相等条件一致。 -/
theorem filter_mod_eq_kummerPairIdx {m : ℕ} (hm : 0 < m) (r : Fin m) :
    (Finset.univ.filter (fun p : Fin m × Fin m =>
      (p.1.val + p.2.val) % m = r.val))
      = Finset.univ.filter (fun p => kummerPairIdx m hm p = r) := by
  ext p
  simp [kummerPairIdx, Fin.ext_iff]

/-- 单个卷积项在曲线点上的读数：`D^k A B·y^r = (A y^i)(B y^j)`。 -/
theorem eval_conv_term {m : ℕ} {D : F[X]} {x y : F}
    (hy : y ^ m = D.eval x) {i j r k : ℕ} (A B : F[X])
    (hdiv : i + j = r + m * k) :
    ((D ^ k * A * B).eval x) * y ^ r
      = (A.eval x * y ^ i) * (B.eval x * y ^ j) := by
  simp only [Polynomial.eval_mul, Polynomial.eval_pow]
  have hD : D.eval x ^ k = y ^ (m * k) := by
    rw [← hy, ← pow_mul]
  rw [hD]
  calc
    y ^ (m * k) * A.eval x * B.eval x * y ^ r
        = A.eval x * B.eval x * y ^ (r + m * k) := by ring
    _ = A.eval x * B.eval x * y ^ (i + j) := by rw [hdiv]
    _ = (A.eval x * y ^ i) * (B.eval x * y ^ j) := by ring

/-- 第 `r` 列乘以 `y^r` 后的读数，等于该循环纤维上所有乘积项之和。 -/
theorem eval_mulMColumn_mul_pow {m : ℕ} (D : F[X])
    (u v : Fin m → F[X]) {x y : F} (hy : y ^ m = D.eval x) (r : Fin m) :
    (mulMColumn m D u v r).eval x * y ^ (r.val)
      = ∑ p ∈ (Finset.univ.filter (fun p : Fin m × Fin m =>
          (p.1.val + p.2.val) % m = r.val)),
          (u p.1).eval x * y ^ (p.1.val) * ((v p.2).eval x * y ^ (p.2.val)) := by
  classical
  unfold mulMColumn
  rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_filter] at hp
  have hr : (p.1.val + p.2.val) % m = r.val := hp.2
  have hdiv0 := Nat.mod_add_div (p.1.val + p.2.val) m
  have hdiv : p.1.val + p.2.val
      = r.val + m * ((p.1.val + p.2.val) / m) := by
    rw [← hr]
    exact hdiv0.symm
  exact eval_conv_term hy (u p.1) (v p.2) hdiv

/-- **循环卷积在曲线点上是乘法**。 -/
theorem cfuncMEval_mulM {m : ℕ} (hm : 0 < m) (D : F[X])
    (u v : CFuncM m D) {x y : F} (hy : y ^ m = D.eval x) :
    cfuncMEval (mulM m D u v) x y = cfuncMEval u x y * cfuncMEval v x y := by
  classical
  let g : Fin m × Fin m → Fin m := kummerPairIdx m hm
  let f : Fin m × Fin m → F := fun p =>
    (u.A p.1).eval x * y ^ (p.1.val) * ((v.A p.2).eval x * y ^ (p.2.val))
  have hcol := eval_mulMColumn_mul_pow D u.A v.A hy
  have hfilter : ∀ r : Fin m,
      (Finset.univ.filter (fun p : Fin m × Fin m =>
        (p.1.val + p.2.val) % m = r.val))
        = Finset.univ.filter (fun p => g p = r) := by
    intro r
    exact filter_mod_eq_kummerPairIdx hm r
  calc
    cfuncMEval (mulM m D u v) x y
        = ∑ r : Fin m, (mulMColumn m D u.A v.A r).eval x * y ^ (r.val) := rfl
    _ = ∑ r : Fin m, ∑ p ∈ (Finset.univ.filter (fun p => g p = r)), f p := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hcol r, hfilter r]
    _ = ∑ p : Fin m × Fin m, f p :=
      Finset.sum_fiberwise_of_maps_to (g := g)
        (s := (Finset.univ : Finset (Fin m × Fin m)))
        (t := (Finset.univ : Finset (Fin m)))
        (fun _ _ => Finset.mem_univ _) f
    _ = ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)), f p := by
      simp
    _ = ∑ i : Fin m, ∑ j : Fin m,
          (u.A i).eval x * y ^ (i.val) * ((v.A j).eval x * y ^ (j.val)) := by
      rw [Finset.sum_product]
    _ = (∑ i : Fin m, (u.A i).eval x * y ^ (i.val))
          * (∑ j : Fin m, (v.A j).eval x * y ^ (j.val)) := by
      exact (Finset.sum_mul_sum Finset.univ Finset.univ
        (fun i : Fin m => (u.A i).eval x * y ^ (i.val))
        (fun j : Fin m => (v.A j).eval x * y ^ (j.val))).symm
    _ = cfuncMEval u x y * cfuncMEval v x y := rfl

end Kummer
end FormalDerivativeRiemann
