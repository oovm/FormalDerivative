import FormalDerivativeParity.Problems.F3GaussSumSq
import FormalDerivativeParity.Problems.F3HighEndCount
import Mathlib.Basic.Complex.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.NormNum.Prime

set_option linter.style.haveILetI false

/-!
# 迹-范数混合计数：特征和闭式（路线 i，block16）

§4 的核心局部条件是
$$\operatorname{Tr}\beta=t,\qquad N(u-\beta)=c.$$
本模块把它拆成两步精确计算：

* `traceCharNormSum`：对加法特征参数 $v\in\mathbb F_3$，计算
  $\sum_\beta \psi(-v\operatorname{Tr}\beta)\,\tilde\chi(u-\beta)$；
  $v=0$ 时为 $0$（特征和），$v\ne0$ 时为
  $\psi(-v\operatorname{Tr}u)\,\tilde\chi(v)\,G$（平移 + 缩放律）。
* 下一逻辑块用 $\mathbb F_3$ 上的正交性反演迹纤维，得到
  $\sum_{\operatorname{Tr}\beta=t}\tilde\chi(u-\beta)$ 的两项闭式，
  再用 $(\tilde\chi^2\pm\tilde\chi)/2$ 给出 $N(u-\beta)=1,2$ 的精确计数。

这些恒等式把 §4 的迹-范数混合条件化为主项 $3^{n-1}$ 与误差
$O(3^{n/2})$，但**不**直接蕴含 `cubeHit`：不可约性是更高阶的全局条件。
-/

noncomputable section

namespace FormalDerivativeParity

attribute [local instance] Classical.propDecidable

/-- 基域标量穿过迹：$\operatorname{Tr}(v\gamma)=v\operatorname{Tr}\gamma$。 -/
lemma trace_algebraMap_mul {n : ℕ} [NeZero n]
    (v : ZMod 3) (γ : FiniteField.Extension (ZMod 3) 3 n) :
    Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
        (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) v * γ) =
      v * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ := by
  rw [← Algebra.smul_def, map_smul]
  simp [smul_eq_mul]

/-- 加法特征扭转的迹-范数混合和
$T_v(u)=\sum_\beta\psi(-v\operatorname{Tr}\beta)\tilde\chi(u-\beta)$。 -/
def traceCharNormSum {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (v : ZMod 3) (u : FiniteField.Extension (ZMod 3) 3 n) : ℂ :=
  ∑ β : FiniteField.Extension (ZMod 3) 3 n,
    psi (-v * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β) *
      chiTilde (u - β)

/-- $v=0$ 时混合和退化为 $\sum_\beta\tilde\chi(u-\beta)=0$。 -/
theorem traceCharNormSum_zero {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n)
    (u : FiniteField.Extension (ZMod 3) 3 n) :
    traceCharNormSum (0 : ZMod 3) u = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  unfold traceCharNormSum
  have h1 : ∀ β : FiniteField.Extension (ZMod 3) 3 n,
      psi (-(0 : ZMod 3) * Algebra.trace (ZMod 3)
        (FiniteField.Extension (ZMod 3) 3 n) β) = 1 := by
    intro β
    rw [neg_zero, zero_mul, psi_zero]
  simp_rw [h1, one_mul]
  set e : Equiv (FiniteField.Extension (ZMod 3) 3 n)
      (FiniteField.Extension (ZMod 3) 3 n) :=
    { toFun := fun β => u - β,
      invFun := fun γ => u - γ,
      left_inv := fun β => by simp,
      right_inv := fun γ => by simp }
  calc ∑ β : FiniteField.Extension (ZMod 3) 3 n, chiTilde (u - β)
      = ∑ γ : FiniteField.Extension (ZMod 3) 3 n, chiTilde γ :=
        Equiv.sum_comp e (fun γ => chiTilde γ)
    _ = 0 := sum_chiTilde_eq_zero hn

/-- $v\ne0$ 时混合和的闭式：
$T_v(u)=\psi(-v\operatorname{Tr}u)\,\tilde\chi(v)\,G$。 -/
theorem traceCharNormSum_eq {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (v : ZMod 3) (hv : v ≠ 0) (u : FiniteField.Extension (ZMod 3) 3 n) :
    traceCharNormSum v u =
      psi (-v * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) u) *
        chiTilde (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) v) *
        gaussSum (n := n) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  let L := FiniteField.Extension (ZMod 3) 3 n
  set e : Equiv L L :=
    { toFun := fun β => u - β,
      invFun := fun γ => u - γ,
      left_inv := fun β => by simp,
      right_inv := fun γ => by simp }
  have hvL : algebraMap (ZMod 3) L v ≠ 0 := by
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (ZMod 3) L)).not.mpr hv
  unfold traceCharNormSum
  calc ∑ β : L, psi (-v * Algebra.trace (ZMod 3) L β) * chiTilde (u - β)
      = ∑ γ : L, psi (-v * Algebra.trace (ZMod 3) L (u - γ)) *
          chiTilde (u - (u - γ)) := (Equiv.sum_comp e _).symm
    _ = ∑ γ : L, psi (-v * (Algebra.trace (ZMod 3) L u -
          Algebra.trace (ZMod 3) L γ)) * chiTilde γ := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [map_sub (Algebra.trace (ZMod 3) L), show u - (u - γ) = γ by simp]
    _ = ∑ γ : L, (psi (-v * Algebra.trace (ZMod 3) L u) *
          psi (v * Algebra.trace (ZMod 3) L γ)) * chiTilde γ := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [show -v * (Algebra.trace (ZMod 3) L u - Algebra.trace (ZMod 3) L γ) =
            -v * Algebra.trace (ZMod 3) L u + v * Algebra.trace (ZMod 3) L γ by ring,
          psi_add]
    _ = psi (-v * Algebra.trace (ZMod 3) L u) *
          ∑ γ : L, psi (Algebra.trace (ZMod 3) L
            (algebraMap (ZMod 3) L v * γ)) * chiTilde γ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro γ _
        rw [trace_algebraMap_mul]
        ring
    _ = psi (-v * Algebra.trace (ZMod 3) L u) *
          (chiTilde (algebraMap (ZMod 3) L v) * gaussSum (n := n)) := by
        rw [gaussSum_scale (algebraMap (ZMod 3) L v) hvL]
    _ = psi (-v * Algebra.trace (ZMod 3) L u) *
          chiTilde (algebraMap (ZMod 3) L v) * gaussSum (n := n) := by ring

/-- $\psi(-1)=\omega^2$、$\psi(-2)=\omega$。 -/
private lemma psi_neg_one : psi (-1 : ZMod 3) = omega3 ^ 2 := by
  rw [show (-1 : ZMod 3) = 2 by decide, psi_two]

private lemma psi_neg_two : psi (-2 : ZMod 3) = omega3 := by
  rw [show (-2 : ZMod 3) = 1 by decide, psi_one]

/-- 迹纤维的示性函数：$3[\operatorname{Tr}\beta=t]
=1+\psi(t-\operatorname{Tr}\beta)+\psi(2t-2\operatorname{Tr}\beta)$。 -/
lemma trace_indicator_three {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (t : ZMod 3) (β : FiniteField.Extension (ZMod 3) 3 n) :
    (if Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = t
      then (3 : ℂ) else 0) =
      1 + psi (t - Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β) +
        psi (2 * t - 2 * Algebra.trace (ZMod 3)
          (FiniteField.Extension (ZMod 3) 3 n) β) := by
  have horth := psi_sum_eq_ite (t - Algebra.trace (ZMod 3)
    (FiniteField.Extension (ZMod 3) 3 n) β)
  rw [sum_ZMod_three] at horth
  rw [show (0 : ZMod 3) * (t - Algebra.trace (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n) β) = 0 by ring, psi_zero,
    show (1 : ZMod 3) * (t - Algebra.trace (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n) β) =
      t - Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β by simp,
    show (2 : ZMod 3) * (t - Algebra.trace (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n) β) =
      2 * t - 2 * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β by ring] at horth
  have hz : t - Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 0 ↔
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = t := by
    rw [sub_eq_zero]
    exact eq_comm
  have hite : (if Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = t
        then (3 : ℂ) else 0) =
      (if t - Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 0
        then 3 else 0) := by
    by_cases h : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = t
    · rw [if_pos h, if_pos (hz.mpr h)]
    · rw [if_neg h, if_neg (fun h0 => h (hz.mp h0))]
  rw [hite, ← horth]

/-- **迹纤维上的二次特征和**：
$\sum_{\operatorname{Tr}\beta=t}\tilde\chi(u-\beta)$ 的闭式。

$n$ 为奇数时 $\tilde\chi(2)=-1$，故两个非平凡加法特征项互为相反数，
和为 $\frac{G}{3}\big(\psi(t-T)-\psi(2t-2T)\big)$（$T=\operatorname{Tr}u$）。 -/
theorem traceFiber_chiSum_eq {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n)
    (hodd : Odd n) (t : ZMod 3) (u : FiniteField.Extension (ZMod 3) 3 n) :
    ∑ β ∈ (Finset.univ : Finset (FiniteField.Extension (ZMod 3) 3 n)).filter
        (fun β => Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = t),
        chiTilde (u - β) =
      (gaussSum (n := n) / 3) *
        (psi (t - Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) u) -
          psi (2 * t - 2 * Algebra.trace (ZMod 3)
            (FiniteField.Extension (ZMod 3) 3 n) u)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  let L := FiniteField.Extension (ZMod 3) 3 n
  let T := Algebra.trace (ZMod 3) L u
  have hchi2 : chiTilde (algebraMap (ZMod 3) L (2 : ZMod 3)) = (-1 : ℂ) := by
    unfold chiTilde
    rw [Algebra.norm_algebraMap]
    have hfr : Module.finrank (ZMod 3) L = n := by
      have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
      simpa using this
    rw [hfr]
    obtain ⟨m, hm⟩ := hodd
    rw [hm]
    have hpow : (2 : ZMod 3) ^ (2 * m + 1) = 2 := by
      rw [pow_add, pow_mul, pow_one, zmod3_two_sq, one_pow, one_mul]
    rw [hpow, eta_two]
  have hsum : (3 : ℂ) * ∑ β ∈ (Finset.univ : Finset L).filter
        (fun β => Algebra.trace (ZMod 3) L β = t), chiTilde (u - β) =
      traceCharNormSum 0 u + psi t * traceCharNormSum 1 u +
        psi (2 * t) * traceCharNormSum 2 u := by
    rw [Finset.sum_filter, Finset.mul_sum]
    have hpoint : ∀ β ∈ (Finset.univ : Finset L),
        3 * (if Algebra.trace (ZMod 3) L β = t then chiTilde (u - β) else 0) =
          chiTilde (u - β) +
            psi t * (psi (-1 * Algebra.trace (ZMod 3) L β) * chiTilde (u - β)) +
            psi (2 * t) * (psi (-2 * Algebra.trace (ZMod 3) L β) * chiTilde (u - β)) := by
      intro β _
      have hleft : 3 * (if Algebra.trace (ZMod 3) L β = t then chiTilde (u - β) else 0) =
          (if Algebra.trace (ZMod 3) L β = t then (3 : ℂ) else 0) * chiTilde (u - β) := by
        split_ifs <;> simp
      rw [hleft, trace_indicator_three t β]
      rw [show t - Algebra.trace (ZMod 3) L β =
          t + (-1 : ZMod 3) * Algebra.trace (ZMod 3) L β by ring,
        show 2 * t - 2 * Algebra.trace (ZMod 3) L β =
          2 * t + (-2 : ZMod 3) * Algebra.trace (ZMod 3) L β by ring,
        psi_add, psi_add]
      simp only [mul_add, add_mul]
      ring
    rw [Finset.sum_congr rfl hpoint]
    simp_rw [Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hz0 : ∑ β : L, chiTilde (u - β) = traceCharNormSum 0 u := by
      unfold traceCharNormSum
      apply Finset.sum_congr rfl
      intro β _
      rw [show -(0 : ZMod 3) * Algebra.trace (ZMod 3) L β = 0 by ring, psi_zero, one_mul]
    have hz1 : (∑ β : L, psi (-1 * Algebra.trace (ZMod 3) L β) * chiTilde (u - β)) =
        traceCharNormSum 1 u := by
      unfold traceCharNormSum
      apply Finset.sum_congr rfl
      intro β _
      congr 2
    have hz2 : (∑ β : L, psi (-2 * Algebra.trace (ZMod 3) L β) * chiTilde (u - β)) =
        traceCharNormSum 2 u := by
      unfold traceCharNormSum
      apply Finset.sum_congr rfl
      intro β _
      rfl
    rw [hz0, hz1, hz2]
  rw [traceCharNormSum_zero hn,
    traceCharNormSum_eq 1 zmod3_one_ne_zero u,
    traceCharNormSum_eq 2 zmod3_two_ne_zero u] at hsum
  have hp1 : psi t * psi (-T) = psi (t - T) := by
    rw [← psi_add]
    congr 1
    ring
  have hp2 : psi (2 * t) * psi T = psi (2 * t + T) := by
    rw [← psi_add]
  have hT : T = -2 * T := by rw [zmod3_neg_two_eq_one, one_mul]
  rw [show algebraMap (ZMod 3) L (1 : ZMod 3) = 1 by simp, chiTilde_one,
    show -1 * T = -T by ring, hchi2,
    show -2 * T = T by rw [zmod3_neg_two_eq_one, one_mul]] at hsum
  have he1 : psi t * (psi (-T) * 1 * (gaussSum (n := n))) =
      psi (t - T) * (gaussSum (n := n)) := by
    rw [mul_one, ← mul_assoc, hp1]
  have he2 : psi (2 * t) * (psi T * (-1 : ℂ) * (gaussSum (n := n))) =
      -psi (2 * t + T) * (gaussSum (n := n)) := by
    calc psi (2 * t) * (psi T * (-1 : ℂ) * (gaussSum (n := n)))
        = -(psi (2 * t) * psi T) * (gaussSum (n := n)) := by ring
      _ = -psi (2 * t + T) * (gaussSum (n := n)) := by rw [hp2]
  rw [he1, he2] at hsum
  have hsecond : 2 * t + T = 2 * t - 2 * T := by
    rw [zmod3_two_eq_neg_one]
    ring
  have hsum' : (3 : ℂ) * ∑ β ∈ (Finset.univ : Finset L).filter
        (fun β => Algebra.trace (ZMod 3) L β = t), chiTilde (u - β) =
      (psi (t - T) - psi (2 * t - 2 * T)) * (gaussSum (n := n)) := by
    calc (3 : ℂ) * ∑ β ∈ (Finset.univ : Finset L).filter
          (fun β => Algebra.trace (ZMod 3) L β = t), chiTilde (u - β)
        = 0 + psi (t - T) * (gaussSum (n := n)) +
            -psi (2 * t + T) * (gaussSum (n := n)) := hsum
      _ = (psi (t - T) - psi (2 * t - 2 * T)) * (gaussSum (n := n)) := by
          rw [hsecond]
          ring
  calc ∑ β ∈ (Finset.univ : Finset L).filter
        (fun β => Algebra.trace (ZMod 3) L β = t), chiTilde (u - β)
      = ((3 : ℂ) * ∑ β ∈ (Finset.univ : Finset L).filter
          (fun β => Algebra.trace (ZMod 3) L β = t), chiTilde (u - β)) / 3 := by
        field_simp
    _ = ((psi (t - T) - psi (2 * t - 2 * T)) * (gaussSum (n := n))) / 3 := by
        rw [hsum']
    _ = ((gaussSum (n := n)) / 3) * (psi (t - T) - psi (2 * t - 2 * T)) := by ring

/-- 迹 $t$ 纤维。 -/
def traceFiberSet (n : ℕ) [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (t : ZMod 3) :
    Finset (FiniteField.Extension (ZMod 3) 3 n) :=
  Finset.univ.filter fun β =>
    Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = t

/-- 迹-范数联合纤维：$\operatorname{Tr}\beta=t$ 且 $N(u-\beta)=c$。 -/
def traceNormFiberSet (n : ℕ) [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (t c : ZMod 3)
    (u : FiniteField.Extension (ZMod 3) 3 n) :
    Finset (FiniteField.Extension (ZMod 3) 3 n) :=
  (traceFiberSet n t).filter fun β =>
    Algebra.norm (ZMod 3) (u - β) = c

/-- 非零参数的负迹特征和为零。 -/
private lemma sum_psi_neg_trace_mul {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (v : ZMod 3) (hv : v ≠ 0) :
    ∑ β : FiniteField.Extension (ZMod 3) 3 n,
      psi (-v * Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β) = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let L := FiniteField.Extension (ZMod 3) 3 n
  have hvL : algebraMap (ZMod 3) L (-v) ≠ 0 := by
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (ZMod 3) L)).not.mpr
      (neg_ne_zero.mpr hv)
  have h := sum_psi_trace_mul_ne (algebraMap (ZMod 3) L (-v)) hvL
  rw [← h]
  apply Finset.sum_congr rfl
  intro β _
  rw [trace_algebraMap_mul]

/-- 每个迹纤维的基数都是 $3^{n-1}$。 -/
theorem card_traceFiberSet {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n) (t : ZMod 3) :
    (traceFiberSet n t).card = 3 ^ (n - 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  let L := FiniteField.Extension (ZMod 3) 3 n
  have hzero1 := sum_psi_neg_trace_mul (n := n) (1 : ZMod 3) zmod3_one_ne_zero
  have hzero2 := sum_psi_neg_trace_mul (n := n) (2 : ZMod 3) zmod3_two_ne_zero
  have hsum : (3 : ℂ) * ((traceFiberSet n t).card : ℂ) = (3 ^ n : ℂ) := by
    have h : ∑ β : L, (if Algebra.trace (ZMod 3) L β = t then (3 : ℂ) else 0) =
        ∑ β : L, (1 + psi (t - Algebra.trace (ZMod 3) L β) +
          psi (2 * t - 2 * Algebra.trace (ZMod 3) L β)) :=
      Finset.sum_congr rfl (fun β _ => trace_indicator_three t β)
    have hlhs : ∑ β : L, (if Algebra.trace (ZMod 3) L β = t then (3 : ℂ) else 0) =
        (3 : ℂ) * ((traceFiberSet n t).card : ℂ) := by
      rw [traceFiberSet, Finset.card_filter]
      push_cast
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      split_ifs <;> norm_num
    rw [hlhs] at h
    rw [h, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : ∑ β : L, psi (t - Algebra.trace (ZMod 3) L β) = 0 := by
      rw [show (fun β => psi (t - Algebra.trace (ZMod 3) L β)) =
          fun β => psi t * psi (-1 * Algebra.trace (ZMod 3) L β) by
        funext β
        rw [← psi_add]
        congr 1
        ring]
      have hf : ∑ β : L, psi t * psi (-1 * Algebra.trace (ZMod 3) L β) =
          psi t * ∑ β : L, psi (-1 * Algebra.trace (ZMod 3) L β) :=
        (Finset.mul_sum ..).symm
      rw [hf, hzero1, mul_zero]
    have hs2 : ∑ β : L, psi (2 * t - 2 * Algebra.trace (ZMod 3) L β) = 0 := by
      rw [show (fun β => psi (2 * t - 2 * Algebra.trace (ZMod 3) L β)) =
          fun β => psi (2 * t) * psi (-2 * Algebra.trace (ZMod 3) L β) by
        funext β
        rw [← psi_add]
        congr 1
        ring]
      have hf : ∑ β : L, psi (2 * t) * psi (-2 * Algebra.trace (ZMod 3) L β) =
          psi (2 * t) * ∑ β : L, psi (-2 * Algebra.trace (ZMod 3) L β) :=
        (Finset.mul_sum ..).symm
      rw [hf, hzero2, mul_zero]
    rw [hs1, hs2, add_zero, add_zero, Finset.sum_const, Finset.card_univ,
      card_extension_zmod3, nsmul_eq_mul, mul_one]
    norm_cast
  have hpow : (3 ^ n : ℂ) = 3 * (3 ^ (n - 1) : ℂ) := by
    have hnat : 3 ^ n = 3 * 3 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn]
      rw [pow_add, pow_one]
      ring
    norm_cast
  have hc : ((traceFiberSet n t).card : ℂ) = (3 ^ (n - 1) : ℂ) :=
    mul_left_cancel₀ (by norm_num) (hsum.trans hpow)
  exact_mod_cast hc

/-- 迹纤维上 $\tilde\chi(u-\beta)^2$ 的和：等于纤维大小减去 $u$（若 $u$ 在纤维中）。 -/
theorem sum_chiTilde_sq_traceFiber {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (t : ZMod 3) (u : FiniteField.Extension (ZMod 3) 3 n) :
    ∑ β ∈ traceFiberSet n t, chiTilde (u - β) ^ 2 =
      ((traceFiberSet n t).card : ℂ) -
        (if u ∈ traceFiberSet n t then (1 : ℂ) else 0) := by
  classical
  have hpoint : ∀ β : FiniteField.Extension (ZMod 3) 3 n,
      chiTilde (u - β) ^ 2 = 1 - (if u - β = 0 then (1 : ℂ) else 0) := by
    intro β
    by_cases h : u - β = 0
    · rw [h, chiTilde_zero]
      simp
    · rw [if_neg h, pow_two, chiTilde_sq (u - β) h]
      ring
  rw [Finset.sum_congr rfl (fun β _ => hpoint β), Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have hcond : ∀ β : FiniteField.Extension (ZMod 3) 3 n,
      (if u - β = 0 then (1 : ℂ) else 0) = (if β = u then (1 : ℂ) else 0) := by
    intro β
    have hz : u - β = 0 ↔ β = u := by
      rw [sub_eq_zero]
      exact eq_comm
    by_cases h : β = u
    · rw [if_pos h, if_pos (hz.mpr h)]
    · rw [if_neg h, if_neg (fun h0 => h (hz.mp h0))]
  simp_rw [hcond]
  by_cases hu : u ∈ traceFiberSet n t
  · rw [if_pos hu, Finset.sum_ite_eq' (traceFiberSet n t) u (fun _ => (1 : ℂ)),
      if_pos hu]
  · rw [if_neg hu]
    apply Finset.sum_eq_zero
    intro β hβ
    have hβu : β ≠ u := by
      intro h
      rw [h] at hβ
      exact hu hβ
    rw [if_neg hβu]

/-- **范数类基数的精确特征公式**：$c\in\{1,2\}$ 时
$$2N(t,u,c)=|F_t|-\mathbf1_{u\in F_t}+\eta(c)\sum_{\beta\in F_t}\tilde\chi(u-\beta).$$ -/
theorem card_traceNormFiber_eq {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n)
    (t c : ZMod 3) (hc : c = 1 ∨ c = 2)
    (u : FiniteField.Extension (ZMod 3) 3 n) :
    2 * ((traceNormFiberSet n t c u).card : ℂ) =
      ((3 ^ (n - 1) : ℂ) - (if u ∈ traceFiberSet n t then (1 : ℂ) else 0)) +
        eta c * ∑ β ∈ traceFiberSet n t, chiTilde (u - β) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hpoint : ∀ β : FiniteField.Extension (ZMod 3) 3 n,
      2 * (if Algebra.norm (ZMod 3) (u - β) = c then (1 : ℂ) else 0) =
        chiTilde (u - β) ^ 2 + eta c * chiTilde (u - β) := by
    intro β
    have hN := zmod3_eq_zero_one_two (Algebra.norm (ZMod 3) (u - β))
    rcases hc with rfl | rfl
    · rcases hN with hN | hN | hN
      · rw [chiTilde, hN, eta_zero]
        simp [zmod3_zero_ne_one, zmod3_zero_ne_two]
      · rw [chiTilde, hN, eta_one]
        norm_num
      · rw [chiTilde, hN, eta_two, eta_one, pow_two]
        simp [zmod3_two_ne_one]
    · rcases hN with hN | hN | hN
      · rw [chiTilde, hN, eta_zero]
        simp [zmod3_zero_ne_two]
      · rw [chiTilde, hN, eta_one, eta_two, pow_two]
        simp [zmod3_one_ne_two]
      · rw [chiTilde, hN, eta_two]
        norm_num
  have hsum : 2 * ((traceNormFiberSet n t c u).card : ℂ) =
      ∑ β ∈ traceFiberSet n t,
        (chiTilde (u - β) ^ 2 + eta c * chiTilde (u - β)) := by
    rw [traceNormFiberSet]
    have hleft : ((traceFiberSet n t).filter fun β =>
          Algebra.norm (ZMod 3) (u - β) = c).card =
        ∑ β ∈ traceFiberSet n t,
          (if Algebra.norm (ZMod 3) (u - β) = c then (1 : ℂ) else 0) := by
      rw [Finset.card_filter]
      push_cast
      rw [Finset.sum_ite]
    rw [hleft, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun β _ => hpoint β)
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_chiTilde_sq_traceFiber,
    card_traceFiberSet hn]
  push_cast
  ring

/-- 代入高斯和闭式后的完全显式版本（$n$ 奇）。 -/
theorem card_traceNormFiber_closed {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n)
    (hodd : Odd n) (t c : ZMod 3) (hc : c = 1 ∨ c = 2)
    (u : FiniteField.Extension (ZMod 3) 3 n) :
    2 * ((traceNormFiberSet n t c u).card : ℂ) =
      ((3 ^ (n - 1) : ℂ) - (if u ∈ traceFiberSet n t then (1 : ℂ) else 0)) +
        eta c * ((gaussSum (n := n)) / 3) *
          (psi (t - Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) u) -
           psi (2 * t - 2 * Algebra.trace (ZMod 3)
             (FiniteField.Extension (ZMod 3) 3 n) u)) := by
  rw [card_traceNormFiber_eq hn t c hc u]
  have hchi := traceFiber_chiSum_eq hn hodd t u
  exact congrArg (fun z : ℂ =>
    ((3 ^ (n - 1) : ℂ) - (if u ∈ traceFiberSet n t then (1 : ℂ) else 0)) + eta c * z) hchi |>.trans (by ring)

end FormalDerivativeParity
