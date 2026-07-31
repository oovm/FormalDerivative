import FormalDerivativeParity.Problems.F3QuadraticGauss
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

set_option linter.style.haveILetI false

/-!
# 二次高斯和的模长：$G\,G' = 3^n$（路线 i 核心计数）

承接 `F3QuadraticGauss`。本模块证明固定三元域 $\mathbb F_{3^n}$ 上
二次高斯和 $G=\sum_\gamma \psi(\operatorname{Tr}\gamma)\,\tilde\chi(\gamma)$
与其翻转 $G'=\sum_\gamma \psi(-\operatorname{Tr}\gamma)\,\tilde\chi(\gamma)$
的乘积恰为 $3^n$（即 $|G|^2 = 3^n$）。

证明完全初等：

1. 乘积展开为二重和 $\sum_{x,y}\tilde\chi(xy)\,\psi(\operatorname{Tr}(x-y))$；
2. 对每个 $y$ 作代换 $x = y z$（$y\ne0$ 时是双射；$y=0$ 时两边皆 $0$，
   右端用到 $\sum_z\tilde\chi(z)=0$），得 $\sum_{y,z}\tilde\chi(z)\,
   \psi(\operatorname{Tr}(y(z-1)))$；
3. 交换求和并用**迹配对非退化**（`traceForm_nondegenerate`，有限域扩张可分）：
   $\sum_y \psi(\operatorname{Tr}(u y)) = 3^n\,[u=0]$；
4. 只剩 $z=1$ 一项：$G\,G' = \tilde\chi(1)\cdot 3^n = 3^n$。

由此立得 $G^2 = \tilde\chi(-1)\cdot 3^n = -3^n$（下一块）。
-/

noncomputable section

namespace FormalDerivativeParity

/-- 迹配对非退化：$u\ne0$ 时存在 $w$ 使 $\operatorname{Tr}(uw)\ne0$。 -/
private lemma exists_trace_mul_ne_zero {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (u : FiniteField.Extension (ZMod 3) 3 n) (hu : u ≠ 0) :
    ∃ w : FiniteField.Extension (ZMod 3) 3 n,
      Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * w) ≠ 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  by_contra! hf
  exact hu ((traceForm_nondegenerate (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)).1 u
    (by simpa [Algebra.traceForm_apply] using hf))

/-- 域 $\mathbb F_{3^n}$ 的势。 -/
lemma card_extension_zmod3 {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] :
    Fintype.card (FiniteField.Extension (ZMod 3) 3 n) = 3 ^ n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h3 : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [← Nat.card_eq_fintype_card, FiniteField.natCard_extension, h3]

/-- 加法特征沿迹的求和（$u=0$）：$\sum_y \psi(\operatorname{Tr}(0\cdot y)) = 3^n$。 -/
lemma sum_psi_trace_mul_zero {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] :
    ∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (0 * y)) =
      (3 ^ n : ℂ) := by
  classical
  have hfun : (fun y => psi (Algebra.trace (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n) (0 * y))) = fun _ => (1 : ℂ) := by
    funext y
    rw [zero_mul, map_zero, psi_zero]
  rw [hfun, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_cast
  exact card_extension_zmod3 (n := n)

/-- 加法特征沿迹的求和（$u\ne0$）：$\sum_y \psi(\operatorname{Tr}(u y)) = 0$。 -/
lemma sum_psi_trace_mul_ne {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (u : FiniteField.Extension (ZMod 3) 3 n) (hu : u ≠ 0) :
    ∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * y)) = 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_trace_mul_ne_zero u hu
  set c := psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * w)) with hc
  have hc1 : c ≠ (1 : ℂ) := psi_ne_one hw
  have hshift : ∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * (y + w))) =
      ∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * y)) := by
    set e : Equiv (FiniteField.Extension (ZMod 3) 3 n)
        (FiniteField.Extension (ZMod 3) 3 n) :=
      { toFun := fun y => y + w,
        invFun := fun y => y - w,
        left_inv := fun y => add_sub_cancel_right y w,
        right_inv := fun y => sub_add_cancel y w }
    simpa [e] using (Equiv.sum_comp e (fun y =>
      psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * y))))
  have hkey : ∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * (y + w))) =
      (∑ y : FiniteField.Extension (ZMod 3) 3 n,
          psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * y))) * c := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_add, map_add, ← psi_add]
  have hS : (∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * y))) * c =
      ∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * y)) := by
    rw [← hkey, hshift]
  have h2 : (∑ y : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * y))) *
        (c - 1) = 0 := by
    rw [mul_sub, mul_one, hS, sub_self]
  exact (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hc1)

/-- 二次高斯和 $G=\sum_\gamma \psi(\operatorname{Tr}\gamma)\,\tilde\chi(\gamma)$。 -/
def gaussSum {n : ℕ} [NeZero n] [Fintype (FiniteField.Extension (ZMod 3) 3 n)] : ℂ :=
  ∑ γ : FiniteField.Extension (ZMod 3) 3 n,
    psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ) * chiTilde γ

/-- 翻转高斯和 $G'=\sum_\gamma \psi(-\operatorname{Tr}\gamma)\,\tilde\chi(\gamma)$。 -/
def gaussSumFlip {n : ℕ} [NeZero n] [Fintype (FiniteField.Extension (ZMod 3) 3 n)] : ℂ :=
  ∑ γ : FiniteField.Extension (ZMod 3) 3 n,
    psi (-Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ) * chiTilde γ

/-- **高斯和模长**：$G\,G' = 3^n$。 -/
theorem gaussSum_mul_flip {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n) :
    (gaussSum (n := n)) * (gaussSumFlip (n := n)) = (3 ^ n : ℂ) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  calc (gaussSum (n := n)) * (gaussSumFlip (n := n))
      = ∑ y : FiniteField.Extension (ZMod 3) 3 n,
          ∑ x : FiniteField.Extension (ZMod 3) 3 n,
            psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (x - y)) *
              chiTilde (x * y) := by
        unfold gaussSum gaussSumFlip
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [show (psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) x) *
              chiTilde x) *
              (psi (-Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) y) *
              chiTilde y) =
            (psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) x) *
              psi (-Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) y)) *
              (chiTilde x * chiTilde y) from by ring,
          ← psi_add, ← chiTilde_mul]
        congr 1
        · rw [← sub_eq_add_neg, ← map_sub (Algebra.trace (ZMod 3)
            (FiniteField.Extension (ZMod 3) 3 n))]
      _ = ∑ y : FiniteField.Extension (ZMod 3) 3 n,
          ∑ z : FiniteField.Extension (ZMod 3) 3 n,
            chiTilde z * psi (Algebra.trace (ZMod 3)
              (FiniteField.Extension (ZMod 3) 3 n) (y * (z - 1))) := by
        apply Finset.sum_congr rfl
        intro y _
        rcases eq_or_ne y 0 with rfl | hy
        · rw [Finset.sum_eq_zero (fun x _ => by
              rw [sub_zero, mul_zero, chiTilde_zero, mul_zero]),
            Finset.sum_congr rfl (fun z _ => by
              rw [zero_mul, map_zero, psi_zero, mul_one]),
            sum_chiTilde_eq_zero hn]
        · have h1 : ∑ x : FiniteField.Extension (ZMod 3) 3 n,
              psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (x - y)) *
                chiTilde (x * y) =
              ∑ z : FiniteField.Extension (ZMod 3) 3 n,
                psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (y * z - y)) *
                  chiTilde ((y * z) * y) := by
            set e : Equiv (FiniteField.Extension (ZMod 3) 3 n)
                (FiniteField.Extension (ZMod 3) 3 n) :=
              { toFun := fun z => y * z,
                invFun := fun x => y⁻¹ * x,
                left_inv := fun z => by
                  show y⁻¹ * (y * z) = z
                  field_simp,
                right_inv := fun x => by
                  show y * (y⁻¹ * x) = x
                  field_simp }
            simpa [e] using (Equiv.sum_comp e (fun x =>
              psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (x - y)) *
                chiTilde (x * y))).symm
          have h2 : ∑ z : FiniteField.Extension (ZMod 3) 3 n,
                psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (y * z - y)) *
                  chiTilde ((y * z) * y) =
              ∑ z : FiniteField.Extension (ZMod 3) 3 n,
                chiTilde z * psi (Algebra.trace (ZMod 3)
                  (FiniteField.Extension (ZMod 3) 3 n) (y * (z - 1))) := by
            apply Finset.sum_congr rfl
            intro z _
            have hs : y * z - y = y * (z - 1) := by rw [mul_sub, mul_one]
            have hp : (y * z) * y = z * (y * y) := by ring
            rw [hs, hp, chiTilde_mul, chiTilde_mul, chiTilde_sq y hy, mul_one, mul_comm]
          rw [h1, h2]
      _ = ∑ z : FiniteField.Extension (ZMod 3) 3 n, chiTilde z *
          ∑ y : FiniteField.Extension (ZMod 3) 3 n,
            psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (y * (z - 1))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.mul_sum]
      _ = ∑ z : FiniteField.Extension (ZMod 3) 3 n, chiTilde z *
          (if z = (1 : FiniteField.Extension (ZMod 3) 3 n) then (3 ^ n : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        have hcomm : ∑ y : FiniteField.Extension (ZMod 3) 3 n,
              psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (y * (z - 1))) =
            ∑ y : FiniteField.Extension (ZMod 3) 3 n,
              psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) ((z - 1) * y)) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [mul_comm]
        rw [hcomm]
        rcases eq_or_ne (z - 1) 0 with hz | hz
        · have hz1 : z = (1 : FiniteField.Extension (ZMod 3) 3 n) :=
            sub_eq_zero.mp hz
          rw [hz, sum_psi_trace_mul_zero, if_pos hz1]
        · rw [sum_psi_trace_mul_ne (z - 1) hz,
            if_neg (fun h => hz (sub_eq_zero.mpr h)), mul_zero]
      _ = chiTilde (1 : FiniteField.Extension (ZMod 3) 3 n) * (3 ^ n : ℂ) := by
        have hmul (z : FiniteField.Extension (ZMod 3) 3 n) :
            chiTilde z *
              (if z = (1 : FiniteField.Extension (ZMod 3) 3 n) then (3 ^ n : ℂ) else 0) =
              (if z = (1 : FiniteField.Extension (ZMod 3) 3 n)
                then chiTilde z * (3 ^ n : ℂ) else 0) := by
          rw [mul_ite, mul_zero]
        rw [Finset.sum_congr rfl (fun z _ => hmul z),
          Finset.sum_ite_eq' Finset.univ (1 : FiniteField.Extension (ZMod 3) 3 n)
            (fun z => chiTilde z * (3 ^ n : ℂ))]
        simp
      _ = (3 ^ n : ℂ) := by
        rw [chiTilde_one, one_mul]

/-- $\sum_{i<n}3^i=(3^n-1)/2$。 -/
lemma sum_pow_three' (n : ℕ) :
    (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) = (3 ^ n - 1) / 2 := by
  have key : ∀ m : ℕ, (∑ i ∈ Finset.range m, (3 : ℕ) ^ i) * 2 + 1 = 3 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [Finset.sum_range_succ, Nat.add_mul, pow_succ]
        generalize (∑ i ∈ Finset.range m, (3 : ℕ) ^ i) = S at ih ⊢
        generalize (3 : ℕ) ^ m = P at ih ⊢
        omega
  have h := key n
  rw [Nat.mul_comm] at h
  generalize (∑ i ∈ Finset.range n, (3 : ℕ) ^ i) = S at h ⊢
  generalize (3 : ℕ) ^ n = P at h ⊢
  exact (Nat.div_eq_of_eq_mul_left (by norm_num : (0 : ℕ) < 2) (by omega)).symm

/-- $G' = \tilde\chi(-1)\,G$（变量替换 $\gamma=-\delta$）。 -/
theorem gaussSumFlip_eq_chiTilde_neg {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] :
    (gaussSumFlip (n := n)) =
      chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) * gaussSum (n := n) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  calc (gaussSumFlip (n := n))
      = ∑ δ : FiniteField.Extension (ZMod 3) 3 n,
          psi (-Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (-δ)) *
            chiTilde (-δ) := by
        unfold gaussSumFlip
        set e : Equiv (FiniteField.Extension (ZMod 3) 3 n)
            (FiniteField.Extension (ZMod 3) 3 n) :=
          { toFun := Neg.neg,
            invFun := Neg.neg,
            left_inv := fun _ => neg_neg _,
            right_inv := fun _ => neg_neg _ }
        simpa [e] using (Equiv.sum_comp e (fun γ =>
          psi (-Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) γ) *
            chiTilde γ)).symm
      _ = ∑ δ : FiniteField.Extension (ZMod 3) 3 n,
          psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) δ) *
            (chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) * chiTilde δ) := by
        apply Finset.sum_congr rfl
        intro δ _
        rw [map_neg, neg_neg,
          show (-δ : FiniteField.Extension (ZMod 3) 3 n) =
            (-1 : FiniteField.Extension (ZMod 3) 3 n) * δ from by ring, chiTilde_mul]
      _ = chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) * gaussSum (n := n) := by
        unfold gaussSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro δ _
        rw [mul_left_comm]

/-- **高斯和平方**：$G^2 = \tilde\chi(-1)\cdot 3^n$。 -/
theorem gaussSum_sq {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n) :
    (gaussSum (n := n)) * gaussSum (n := n) =
      chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) * (3 ^ n : ℂ) := by
  classical
  have hflip := gaussSumFlip_eq_chiTilde_neg (n := n)
  have h1 : chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) *
      ((gaussSum (n := n)) * gaussSum (n := n)) = (3 ^ n : ℂ) := by
    rw [← mul_assoc, ← hflip, mul_comm (gaussSumFlip (n := n)), gaussSum_mul_flip hn]
  have hsq : chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) *
      chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) = (1 : ℂ) :=
    chiTilde_sq (-1) (neg_ne_zero.mpr one_ne_zero)
  calc (gaussSum (n := n)) * gaussSum (n := n)
      = chiTilde (-1) * (chiTilde (-1) * (gaussSum (n := n) * gaussSum (n := n))) := by
        rw [← mul_assoc, hsq, one_mul]
    _ = chiTilde (-1) * (3 ^ n : ℂ) := by rw [h1]

/-- $n$ 为奇数（如 $n=3^k$）时 $\tilde\chi(-1) = -1$。 -/
lemma chiTilde_neg_one_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) :
    chiTilde (-1 : FiniteField.Extension (ZMod 3) 3 n) = (-1 : ℂ) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  unfold chiTilde
  have h2 := FiniteField.algebraMap_norm_eq_pow_sum (K := ZMod 3)
    (L := FiniteField.Extension (ZMod 3) 3 n) (-1 : FiniteField.Extension (ZMod 3) 3 n)
  have hfr : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
    have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
    simpa using this
  have h3card : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hfr, h3card, sum_pow_three'] at h2
  obtain ⟨m, rfl⟩ := hodd
  have hdvd : 2 ∣ 3 ^ (2 * m + 1) - 1 := by
    have h1 : 3 ^ (2 * m + 1) % 2 = 1 := by
      have hm : (3 : ℕ) ≡ 1 [MOD 2] := by decide
      have h2 := Nat.ModEq.pow (2 * m + 1) hm
      rw [one_pow, Nat.ModEq] at h2
      rwa [Nat.mod_eq_of_lt (by norm_num : 1 < 2)] at h2
    omega
  have hM2 : 2 * ((3 ^ (2 * m + 1) - 1) / 2) = 3 ^ (2 * m + 1) - 1 :=
    Nat.mul_div_cancel' hdvd
  have h9 : ((3 : ℕ) ^ 2) ^ m ≡ 1 [MOD 4] := by
    have h1 : (3 : ℕ) ^ 2 ≡ 1 [MOD 4] := by decide
    convert Nat.ModEq.pow m h1 using 1
    rw [one_pow]
  have hmod : (3 : ℕ) ^ (2 * m + 1) % 4 = 3 := by
    rw [Nat.ModEq] at h9
    have heq : (3 : ℕ) ^ (2 * m + 1) = (3 ^ 2) ^ m * 3 := by
      rw [pow_add, pow_mul, pow_one]
    rw [heq, Nat.mul_mod, h9, show (1 : ℕ) % 4 = 1 from by decide,
      show (3 : ℕ) % 4 = 3 from by decide]
  have hpos : 0 < 3 ^ (2 * m + 1) := pow_pos (by norm_num) _
  have hmod2 : (3 ^ (2 * m + 1) - 1) % 4 = 2 := by
    omega
  have hodd_exp : ((3 ^ (2 * m + 1) - 1) / 2) % 2 = 1 := by
    omega
  obtain ⟨t, ht⟩ : ∃ u, (3 ^ (2 * m + 1) - 1) / 2 = 2 * u + 1 := by
    refine ⟨(3 ^ (2 * m + 1) - 1) / 2 / 2, ?_⟩
    have h := Nat.div_add_mod ((3 ^ (2 * m + 1) - 1) / 2) 2
    omega
  have hpow : ((-1 : FiniteField.Extension (ZMod 3) 3 (2 * m + 1))) ^
      ((3 ^ (2 * m + 1) - 1) / 2) = (-1 : FiniteField.Extension (ZMod 3) 3 (2 * m + 1)) := by
    rw [ht, pow_add, pow_mul, pow_one]
    simp
  have hnorm : Algebra.norm (ZMod 3) (-1 : FiniteField.Extension (ZMod 3) 3 (2 * m + 1)) =
      (-1 : ZMod 3) := by
    refine (algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 (2 * m + 1))).injective ?_
    rw [h2, hpow]
    exact ((algebraMap (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 (2 * m + 1))).map_neg 1).symm
  have hneg12 : ((-1 : ZMod 3) = (2 : ZMod 3)) := by
    rw [neg_eq_iff_add_eq_zero]
    have h : ((1 : ZMod 3) + 2 = (3 : ZMod 3)) := by norm_cast
    rw [h]
    simpa using (ZMod.natCast_self 3)
  rw [hnorm, hneg12, eta_two]

/-- $n$ 为奇数时 $G^2 = -3^n$。 -/
theorem gaussSum_sq_neg {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)] (hn : 0 < n) (hodd : Odd n) :
    (gaussSum (n := n)) * gaussSum (n := n) = (-(3 ^ n) : ℂ) := by
  rw [gaussSum_sq hn, chiTilde_neg_one_of_odd hodd]
  ring

/-- **缩放引理**：$u\ne0$ 时 $\sum_\gamma \psi(\operatorname{Tr}(u\gamma))\,\tilde\chi(\gamma)
= \tilde\chi(u)\,G$。 -/
theorem gaussSum_scale {n : ℕ} [NeZero n]
    [Fintype (FiniteField.Extension (ZMod 3) 3 n)]
    (u : FiniteField.Extension (ZMod 3) 3 n) (hu : u ≠ 0) :
    ∑ γ : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * γ)) *
          chiTilde γ =
      chiTilde u * gaussSum (n := n) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  set e : Equiv (FiniteField.Extension (ZMod 3) 3 n)
      (FiniteField.Extension (ZMod 3) 3 n) :=
    { toFun := fun z => u⁻¹ * z,
      invFun := fun z => u * z,
      left_inv := fun z => by field_simp,
      right_inv := fun z => by field_simp }
  have h1 : u * u⁻¹ = (1 : FiniteField.Extension (ZMod 3) 3 n) := by field_simp
  have h2 : chiTilde (u * u⁻¹) = (1 : ℂ) := by rw [h1, chiTilde_one]
  have hchi : chiTilde (u⁻¹ : FiniteField.Extension (ZMod 3) 3 n) = chiTilde u := by
    refine mul_left_cancel₀ (chiTilde_ne_zero u hu) ?_
    rw [← chiTilde_mul, h2, ← chiTilde_sq u hu]
  calc ∑ γ : FiniteField.Extension (ZMod 3) 3 n,
        psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * γ)) *
          chiTilde γ
      = ∑ z : FiniteField.Extension (ZMod 3) 3 n,
          psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) z) *
            chiTilde (u⁻¹ * z) := by
        rw [← Equiv.sum_comp e (fun γ =>
          psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (u * γ)) *
            chiTilde γ)]
        apply Finset.sum_congr rfl
        intro z _
        change psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
            (u * (u⁻¹ * z))) * chiTilde (u⁻¹ * z) =
          psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) z) *
            chiTilde (u⁻¹ * z)
        have huz : u * (u⁻¹ * z) = z := by
          rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
        rw [huz]
      _ = ∑ z : FiniteField.Extension (ZMod 3) 3 n,
          psi (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) z) *
            (chiTilde u * chiTilde z) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [chiTilde_mul, hchi]
      _ = chiTilde u * gaussSum (n := n) := by
        unfold gaussSum
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [mul_left_comm]

end FormalDerivativeParity
