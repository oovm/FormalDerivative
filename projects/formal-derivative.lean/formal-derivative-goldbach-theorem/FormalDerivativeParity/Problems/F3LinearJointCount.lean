import FormalDerivativeParity.Problems.F3CubeFactorCriterion
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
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
# 线性坏集的联合计数（block19）

`cubeHit` 的候选集是迹 $1$ 的 $\beta$，坏集 $B_a$ 是使 $P_\beta$ 在底域点 $a$
有根者。本模块把两个坏集的交集精确分解为可独立估计的特征和：

* `sum_chiTilde_quadratic_ne_zero`：未扭转的两点线性和
  $\sum_v\tilde\chi(v(v+c))=-1$（$c\ne0$），由 $u\mapsto1+u^{-1}$
  把二次特征和化为全和非零元的和，纯初等；
* `card_linearBadSet_inter_decomp`：对 $a\ne b$，
  $4\,|B_a\cap B_b|$ 等于迹 $2$ 纤维上的常数项、两个单点高斯项与
  一个两点扭向和项 $T_{ab}$ 之和。单点项已由块16闭合，
  $T_{ab}$ 是剩余的正则（Kloosterman 型）输入。

这是把"三个底域点的联合容斥"归约为单一显式双线性和的精确账本。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial

attribute [local instance] Classical.propDecidable

private abbrev L3 (n : ℕ) := FiniteField.Extension (ZMod 3) 3 n

private lemma eta_one_val : (eta (1 : ZMod 3) : ℂ) = 1 := by
  unfold eta
  simp

private lemma eta_two_val : (eta (2 : ZMod 3) : ℂ) = -1 := by
  unfold eta
  simp [show (2 : ZMod 3) ≠ 1 from by decide]

/-- $\mathbb F_3$ 中的两个常数等式。 -/
private lemma zero_sub_one_zmod3 : (0 : ZMod 3) - 1 = 2 := by decide

private lemma zero_sub_two_zmod3 : (0 : ZMod 3) - 2 = 1 := by decide

private lemma two_eq_neg_one_zmod3 : (2 : ZMod 3) = -1 := by decide

private lemma two_ne_zero_zmod3 : (2 : ZMod 3) ≠ 0 := by decide

private lemma one_sub_zero_zmod3 : (1 : ZMod 3) - 0 = 1 := by decide

private lemma two_sub_zero_zmod3 : (2 : ZMod 3) - 0 = 2 := by decide

private lemma two_sub_one_zmod3 : (2 : ZMod 3) - 1 = 1 := by decide

private lemma one_sub_two_zmod3 : (1 : ZMod 3) - 2 = 2 := by decide

private lemma zero_ne_one_zmod3 : (0 : ZMod 3) ≠ 1 := by decide

private lemma zero_ne_two_zmod3 : (0 : ZMod 3) ≠ 2 := by decide

private lemma one_ne_two_zmod3 : (1 : ZMod 3) ≠ 2 := by decide

private lemma two_mul_two_zmod3 : (2 : ZMod 3) * 2 = 1 := by decide

private theorem complex_three_pow_cast (n : ℕ) :
    ((3 : ℂ) ^ n) = ((((3 : ℝ) ^ n) : ℝ) : ℂ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      push_cast
      ring

/-- $\mathbb F_3$ 非零元的二次特征取值 $\pm1$。 -/
private lemma eta_ne_zero_eq_one_or_neg_one {a : ZMod 3} (ha : a ≠ 0) :
    eta a = (1 : ℂ) ∨ eta a = -1 := by
  have h12 : a = 1 ∨ a = 2 := by
    revert ha a
    decide
  rcases h12 with rfl | rfl
  · left; exact eta_one_val
  · right; exact eta_two_val

/-- 二次特征在非零元上单值：$\eta(a)=\eta(b)\ne0$ 则 $a=b$。 -/
private lemma eta_eq_eta_of_ne {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : eta a = eta b) : a = b := by
  have key : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
  rcases key a ha with rfl | rfl <;> rcases key b hb with rfl | rfl
  · rfl
  · rw [eta_one_val, eta_two_val] at h
    exact absurd h (by norm_num)
  · rw [eta_two_val, eta_one_val] at h
    exact absurd h (by norm_num)
  · rfl

/-- 二次指示函数：$x,B\in\{\pm1\}$ 时 $[x=B]=(1+Bx)/2$。 -/
private lemma indicator_eq_half {x B : ℂ}
    (hx : x = 1 ∨ x = -1) (hB : B = 1 ∨ B = -1) :
    (if x = B then (1 : ℂ) else 0) = (1 + B * x) / 2 := by
  rcases hx with rfl | rfl <;> rcases hB with rfl | rfl <;> norm_num

/-- 非零元的二次特征平方为一。 -/
theorem chiTilde_ne_zero_mul_self {n : ℕ} [NeZero n]
    (x : L3 n) (hx : x ≠ 0) : chiTilde x * chiTilde x = (1 : ℂ) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hN : Algebra.norm (ZMod 3) x ≠ 0 := by
    intro h
    exact hx (Algebra.norm_eq_zero_iff.mp h)
  show (eta (Algebra.norm (ZMod 3) x) : ℂ) * eta (Algebra.norm (ZMod 3) x) = 1
  rcases zmod3_eq_zero_one_two (Algebra.norm (ZMod 3) x) with h | h | h
  · exact absurd h hN
  · rw [h, eta_one_val]
    ring
  · rw [h, eta_two_val]
    norm_num

/-- 非零元的二次特征取值 $\pm1$。 -/
theorem chiTilde_ne_zero_eq_one_or_neg_one {n : ℕ} [NeZero n]
    (x : L3 n) (hx : x ≠ 0) : chiTilde x = (1 : ℂ) ∨ chiTilde x = -1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hN : Algebra.norm (ZMod 3) x ≠ 0 := by
    intro h
    exact hx (Algebra.norm_eq_zero_iff.mp h)
  rcases zmod3_eq_zero_one_two (Algebra.norm (ZMod 3) x) with h | h | h
  · exact absurd h hN
  · left; show (eta (Algebra.norm (ZMod 3) x) : ℂ) = 1; rw [h, eta_one_val]
  · right; show (eta (Algebra.norm (ZMod 3) x) : ℂ) = -1; rw [h, eta_two_val]

/-- 底域元素的绝对迹为零（$n=3^k$，$k\ge1$）。 -/
private lemma trace_base_eq_zero {n k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = 3 ^ k) (x : ZMod 3) :
    Algebra.trace (ZMod 3) (L3 n) (algebraMap (ZMod 3) (L3 n) x) = 0 := by
  have h3 : 3 ∣ n := by
    rw [hn]
    refine ⟨3 ^ (k - 1), ?_⟩
    have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk', pow_succ]
    exact (mul_comm _ _).symm
  exact trace_algebraMap_eq_zero_of_three_dvd h3 x

/-- **未扭转两点线性和**：$c\ne0$ 时 $\sum_v\tilde\chi(v(v+c))=-1$。 -/
theorem sum_chiTilde_quadratic_ne_zero {n : ℕ} [NeZero n]
    [Fintype (L3 n)] (hn : 0 < n) (c : ZMod 3) (hc : c ≠ 0) :
    ∑ v : L3 n, chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) c)) = (-1 : ℂ) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  let L := L3 n
  have hcu : (algebraMap (ZMod 3) L c : L) ≠ 0 := by
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (ZMod 3) L)).not.mpr hc
  have hscale : ∑ v : L, chiTilde (v * (v + algebraMap (ZMod 3) L c)) =
      ∑ u : L, chiTilde (u * (u + 1)) := by
    set e : Equiv L L :=
      { toFun := fun u => algebraMap (ZMod 3) L c * u,
        invFun := fun v => (algebraMap (ZMod 3) L c)⁻¹ * v,
        left_inv := fun u => inv_mul_cancel_left₀ hcu u,
        right_inv := fun v => mul_inv_cancel_left₀ hcu v }
    calc ∑ v : L, chiTilde (v * (v + algebraMap (ZMod 3) L c))
        = ∑ u : L, chiTilde (algebraMap (ZMod 3) L c * u *
            (algebraMap (ZMod 3) L c * u + algebraMap (ZMod 3) L c)) :=
          (Equiv.sum_comp e _).symm
      _ = ∑ u : L, chiTilde (algebraMap (ZMod 3) L c * algebraMap (ZMod 3) L c *
            (u * (u + 1))) := by
          apply Finset.sum_congr rfl
          intro u _
          congr 1
          ring
      _ = ∑ u : L, (1 : ℂ) * chiTilde (u * (u + 1)) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [chiTilde_mul (algebraMap (ZMod 3) L c * algebraMap (ZMod 3) L c)
              (u * (u + 1)),
            chiTilde_mul (algebraMap (ZMod 3) L c) (algebraMap (ZMod 3) L c),
            chiTilde_ne_zero_mul_self _ hcu]
      _ = ∑ u : L, chiTilde (u * (u + 1)) := by
          apply Finset.sum_congr rfl
          intro u _
          simp
  rw [hscale]
  have hzero : chiTilde ((0 : L) * (0 + 1)) = 0 := by
    rw [show ((0 : L) * (0 + 1)) = (0 : L) from by simp]
    show (eta (Algebra.norm (ZMod 3) (0 : L)) : ℂ) = 0
    rw [Algebra.norm_zero, eta_zero]
  have hsplit : (∑ u : L, chiTilde (u * (u + 1))) =
      (∑ u ∈ (Finset.univ : Finset L).erase 0, chiTilde (u * (u + 1))) := by
    have h1 : ({(0 : L)} : Finset L) ⊆ Finset.univ := Finset.subset_univ _
    have hsd := Finset.sum_sdiff h1 (f := fun u => chiTilde (u * (u + 1)))
    rw [Finset.sum_singleton, hzero, add_zero] at hsd
    have h2 : Finset.univ \ ({(0 : L)} : Finset L) =
        (Finset.univ : Finset L).erase 0 := by
      ext u; simp [Finset.mem_sdiff]
    rw [h2] at hsd
    exact hsd.symm
  rw [hsplit]
  have hpoint : ∀ u ∈ (Finset.univ : Finset L).erase (0 : L),
      chiTilde (u * (u + 1)) = chiTilde (1 + u⁻¹) := by
    intro u hu
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    have harg : u * (u + 1) = u ^ 2 * (1 + u⁻¹) := by
      field_simp [hu0]
    have hsq : (chiTilde (u ^ 2) : ℂ) = 1 := by
      rw [pow_two, chiTilde_mul, chiTilde_ne_zero_mul_self _ hu0]
    rw [harg, chiTilde_mul, hsq, one_mul]
  rw [Finset.sum_congr rfl hpoint]
  have hne1 : ∀ u : L, u ≠ 0 → 1 + u⁻¹ ≠ 1 := by
    intro u hu0 h
    apply_fun (fun x => x - 1) at h
    simp only [add_sub_cancel_left, sub_self] at h
    rw [inv_eq_zero] at h
    exact hu0 h
  have hinv1 : ∀ w : L, w ≠ 1 → (w - 1)⁻¹ ≠ 0 := by
    intro w hw1
    exact inv_ne_zero (sub_ne_zero.mpr hw1)
  have hbij : (∑ u ∈ (Finset.univ : Finset L).erase 0, chiTilde (1 + u⁻¹)) =
      (∑ w ∈ (Finset.univ : Finset L).erase 1, chiTilde w) := by
    refine Finset.sum_bij' (fun u _ => 1 + u⁻¹) (fun w _ => (w - 1)⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      exact Finset.mem_erase.mpr (And.intro (hne1 u hu0) (Finset.mem_univ _))
    · intro w hw
      have hw1 : w ≠ 1 := (Finset.mem_erase.mp hw).1
      exact Finset.mem_erase.mpr (And.intro (hinv1 w hw1) (Finset.mem_univ _))
    · intro u hu
      rw [add_sub_cancel_left, inv_inv]
    · intro w hw
      rw [inv_inv]
      ring
    · intro u _
      rfl
  rw [hbij]
  have herrase : (∑ w ∈ (Finset.univ : Finset L).erase 1, chiTilde w) =
      (∑ w : L, chiTilde w) - chiTilde (1 : L) := by
    have h1 : ({(1 : L)} : Finset L) ⊆ Finset.univ := Finset.subset_univ _
    have hsd := Finset.sum_sdiff h1 (f := fun w => chiTilde w)
    rw [Finset.sum_singleton] at hsd
    have h2 : Finset.univ \ ({(1 : L)} : Finset L) =
        (Finset.univ : Finset L).erase 1 := by
      ext w; simp [Finset.mem_sdiff]
    rw [h2] at hsd
    rw [← hsd]
    ring
  rw [herrase, sum_chiTilde_eq_zero hn]
  have h1 : chiTilde (1 : L) = (1 : ℂ) := by
    show (eta (Algebra.norm (ZMod 3) (1 : L)) : ℂ) = 1
    rw [map_one, eta_one_val]
  rw [h1]
  ring

/-- 坏集成员资格的二次特征刻画（$H(a)\ne0$）。 -/
private lemma mem_linearBadSet_iff_chiTilde {n k : ℕ} [NeZero n]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (H : (ZMod 3)[X]) (a : ZMod 3) (ha : H.eval a ≠ 0)
    (β : L3 n) (hβ : β ∈ traceOneSet n) :
    (X - C a ∣ H ^ 3 - minpoly (ZMod 3) β) ↔
      chiTilde (algebraMap (ZMod 3) (L3 n) a - β) = eta (H.eval a) := by
  have htr : Algebra.trace (ZMod 3) (L3 n) β = 1 := mem_traceOneSet β |>.mp hβ
  constructor
  · intro hdvd
    have hnorm := (cubeLowEnd_X_sub_C_dvd_iff_norm hk hn β htr H a).mp hdvd
    show (eta (Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (L3 n) a - β)) : ℂ) =
      eta (H.eval a)
    rw [hnorm]
    rw [show ((H.eval a : ZMod 3) ^ 3 : ZMod 3) = H.eval a from zmod3_cube_self _]
  · intro hchi
    have hN0 : Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (L3 n) a - β) ≠ 0 := by
      intro hN
      rw [show (chiTilde (algebraMap (ZMod 3) (L3 n) a - β) : ℂ) =
            eta (Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (L3 n) a - β)) from rfl] at hchi
      rw [hN, eta_zero] at hchi
      rcases eta_ne_zero_eq_one_or_neg_one ha with e | e
      · rw [e] at hchi; norm_num at hchi
      · rw [e] at hchi; norm_num at hchi
    have hN : Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (L3 n) a - β) =
        H.eval a := by
      rw [show (chiTilde (algebraMap (ZMod 3) (L3 n) a - β) : ℂ) =
            eta (Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (L3 n) a - β)) from rfl] at hchi
      exact eta_eq_eta_of_ne hN0 ha hchi
    rw [cubeLowEnd_X_sub_C_dvd_iff_norm hk hn β htr H a]
    rw [hN, zmod3_cube_self (H.eval a)]

/-- **两个线性坏集的交集分解**：$a\ne b$、$H(a)H(b)\ne0$ 时，
$4|B_a\cap B_b|$ 等于迹 $2$ 纤维上的常数项 $3^{n-1}$、
两个单点高斯项与两点扭向和 $T_{ab}$ 之和。 -/
theorem card_linearBadSet_inter_decomp {n k : ℕ} [NeZero n]
    [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (H : (ZMod 3)[X]) (a b : ZMod 3) (hab : a ≠ b)
    (ha : H.eval a ≠ 0) (hb : H.eval b ≠ 0) :
    (4 : ℂ) * ((linearBadSet (n := n) H a ∩ linearBadSet H b).card : ℂ) =
      (3 ^ (n - 1) : ℂ)
        + eta (H.eval b) * (∑ v ∈ traceFiberSet n 2, chiTilde v)
        + eta (H.eval a) * (∑ v ∈ traceFiberSet n 2,
            chiTilde (v + algebraMap (ZMod 3) (L3 n) (a - b)))
        + eta (H.eval a) * eta (H.eval b) * (∑ v ∈ traceFiberSet n 2,
            chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) (a - b)))) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  let L := L3 n
  -- 交集 = 双重条件的 filter
  have hset : linearBadSet (n := n) H a ∩ linearBadSet H b =
      (traceOneSet n).filter fun β =>
        X - C a ∣ H ^ 3 - minpoly (ZMod 3) β ∧
          X - C b ∣ H ^ 3 - minpoly (ZMod 3) β := by
    apply Finset.ext
    intro β
    simp only [linearBadSet, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, ha'⟩, _, hb'⟩
      exact ⟨h1, ha', hb'⟩
    · rintro ⟨h1, ha', hb'⟩
      exact ⟨⟨h1, ha'⟩, h1, hb'⟩
  rw [hset]
  -- 基数化为指示函数和
  have hcard : (((traceOneSet n).filter fun β =>
      X - C a ∣ H ^ 3 - minpoly (ZMod 3) β ∧
        X - C b ∣ H ^ 3 - minpoly (ZMod 3) β).card : ℂ) =
      ∑ β ∈ traceOneSet n,
        (if X - C a ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) *
          (if X - C b ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro β hβ
    by_cases h1 : X - C a ∣ H ^ 3 - minpoly (ZMod 3) β
    · by_cases h2 : X - C b ∣ H ^ 3 - minpoly (ZMod 3) β <;> simp [h1, h2]
    · by_cases h2 : X - C b ∣ H ^ 3 - minpoly (ZMod 3) β <;> simp [h1, h2]
  rw [hcard]
  -- 成员资格转成二次特征
  have hchi : ∀ β ∈ traceOneSet n,
      (if X - C a ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) =
        (if chiTilde (algebraMap (ZMod 3) L a - β) = eta (H.eval a) then 1 else 0) := by
    intro β hβ
    by_cases hd : X - C a ∣ H ^ 3 - minpoly (ZMod 3) β
    · rw [if_pos hd,
        if_pos ((mem_linearBadSet_iff_chiTilde hk hn H a ha β hβ).mp hd)]
    · rw [if_neg hd, if_neg (fun hh =>
        hd ((mem_linearBadSet_iff_chiTilde hk hn H a ha β hβ).mpr hh))]
  have hchi' : ∀ β ∈ traceOneSet n,
      (if X - C b ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) =
        (if chiTilde (algebraMap (ZMod 3) L b - β) = eta (H.eval b) then 1 else 0) := by
    intro β hβ
    by_cases hd : X - C b ∣ H ^ 3 - minpoly (ZMod 3) β
    · rw [if_pos hd,
        if_pos ((mem_linearBadSet_iff_chiTilde hk hn H b hb β hβ).mp hd)]
    · rw [if_neg hd, if_neg (fun hh =>
        hd ((mem_linearBadSet_iff_chiTilde hk hn H b hb β hβ).mpr hh))]
  rw [Finset.sum_congr rfl (fun β hβ => by
    rw [hchi β hβ, hchi' β hβ])]
  -- 代入 v = b - β
  have hsub : (∑ β ∈ traceOneSet n,
      (if chiTilde (algebraMap (ZMod 3) L a - β) = eta (H.eval a) then (1 : ℂ) else 0) *
        (if chiTilde (algebraMap (ZMod 3) L b - β) = eta (H.eval b) then (1 : ℂ) else 0)) =
      (∑ v ∈ traceFiberSet n 2,
        (if chiTilde (v + algebraMap (ZMod 3) L (a - b)) = eta (H.eval a) then (1 : ℂ) else 0) *
          (if chiTilde v = eta (H.eval b) then (1 : ℂ) else 0)) := by
    refine Finset.sum_bij' (fun β _ => algebraMap (ZMod 3) L b - β)
      (fun v _ => algebraMap (ZMod 3) L b - v) ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      have htr : Algebra.trace (ZMod 3) L β = 1 := mem_traceOneSet β |>.mp hβ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, trace_base_eq_zero hk hn b, htr]
      exact zmod3_neg_one_eq_two
    · intro v hv
      have htr : Algebra.trace (ZMod 3) L v = 2 := (Finset.mem_filter.mp hv).2
      rw [mem_traceOneSet]
      rw [map_sub, trace_base_eq_zero hk hn b, htr]
      exact zmod3_neg_two_eq_one
    · intro β hβ
      ring
    · intro v hv
      ring
    · intro β hβ
      rw [show (algebraMap (ZMod 3) L b - β) + algebraMap (ZMod 3) L (a - b) =
          algebraMap (ZMod 3) L a - β from by rw [map_sub]; ring]
  rw [hsub]
  -- 逐点展开指示函数
  have hpoint : ∀ v ∈ traceFiberSet n 2,
      (if chiTilde (v + algebraMap (ZMod 3) L (a - b)) = eta (H.eval a) then (1 : ℂ) else 0) *
        (if chiTilde v = eta (H.eval b) then (1 : ℂ) else 0) =
      ((1 + eta (H.eval a) * chiTilde (v + algebraMap (ZMod 3) L (a - b))) / 2) *
        ((1 + eta (H.eval b) * chiTilde v) / 2) := by
    intro v hv
    have htr : Algebra.trace (ZMod 3) L v = 2 := (Finset.mem_filter.mp hv).2
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, map_zero] at htr
      exact zmod3_zero_ne_two htr
    have hvc : v + algebraMap (ZMod 3) L (a - b) ≠ 0 := by
      intro h
      have := congrArg (Algebra.trace (ZMod 3) L) h
      rw [map_add, trace_base_eq_zero hk hn (a - b), add_zero, htr, map_zero] at this
      exact zmod3_two_ne_zero this
    rw [indicator_eq_half (chiTilde_ne_zero_eq_one_or_neg_one _ hvc)
        (eta_ne_zero_eq_one_or_neg_one ha),
      indicator_eq_half (chiTilde_ne_zero_eq_one_or_neg_one _ hv0)
        (eta_ne_zero_eq_one_or_neg_one hb)]
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun v hv => by rw [hpoint v hv])]
  -- 展开乘积并分离四项
  have hexpand : (∑ v ∈ traceFiberSet n 2,
      4 * (((1 + eta (H.eval a) * chiTilde (v + algebraMap (ZMod 3) L (a - b))) / 2) *
        ((1 + eta (H.eval b) * chiTilde v) / 2))) =
      (∑ v ∈ traceFiberSet n 2,
        ((1 : ℂ)
          + eta (H.eval b) * chiTilde v
          + eta (H.eval a) * chiTilde (v + algebraMap (ZMod 3) L (a - b))
          + eta (H.eval a) * eta (H.eval b) *
            chiTilde (v * (v + algebraMap (ZMod 3) L (a - b))))) := by
    apply Finset.sum_congr rfl
    intro v hv
    have htr : Algebra.trace (ZMod 3) L v = 2 := (Finset.mem_filter.mp hv).2
    have hv0 : v ≠ 0 := by
      intro h
      rw [h, map_zero] at htr
      exact zmod3_zero_ne_two htr
    have hx : chiTilde (v + algebraMap (ZMod 3) L (a - b)) * chiTilde v =
        chiTilde (v * (v + algebraMap (ZMod 3) L (a - b))) := by
      rw [← chiTilde_mul (v + algebraMap (ZMod 3) L (a - b)) v]
      congr 1
      ring
    field_simp
    rw [← hx]
    ring
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  have hconst : (∑ v ∈ traceFiberSet n 2, (1 : ℂ)) = (3 ^ (n - 1) : ℂ) := by
    have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    rw [Finset.sum_const, nsmul_eq_mul, card_traceFiberSet hn0 2]
    push_cast
    ring
  rw [hconst]

/-- 两点扭向和 $U_\lambda(c)=\sum_v\psi(\lambda\operatorname{Tr}v)\,
\tilde\chi(v(v+c))$。 -/
def quadTwistSum {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (c l : ZMod 3) : ℂ :=
  ∑ v : L3 n, psi (l * Algebra.trace (ZMod 3) (L3 n) v) *
    chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) c))

/-- $\lambda=0$ 时扭向和退化为未扭转值 $-1$。 -/
theorem quadTwistSum_zero {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : 0 < n) (c : ZMod 3) (hc : c ≠ 0) :
    quadTwistSum (n := n) c 0 = (-1 : ℂ) := by
  classical
  unfold quadTwistSum
  calc ∑ v : L3 n, psi ((0 : ZMod 3) * Algebra.trace (ZMod 3) (L3 n) v) *
        chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) c))
      = ∑ v : L3 n, chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) c)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [zero_mul, psi_zero, one_mul]
    _ = (-1 : ℂ) := sum_chiTilde_quadratic_ne_zero hn c hc

/-- **迹纤维上两点扭向和的展开**：
$T_{ab}=\sum_{\operatorname{Tr}v=2}\tilde\chi(v(v+c))
=\frac13\big(U_0+\psi(2)U_{-1}+\psi(1)U_1\big)$。 -/
theorem pairSum_trace_decomp {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (c : ZMod 3) :
    (∑ v ∈ traceFiberSet n 2, chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) c))) =
      (1 / 3) * (quadTwistSum (n := n) c 0 + psi 2 * quadTwistSum (n := n) c (-1)
        + psi 1 * quadTwistSum (n := n) c 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  let L := L3 n
  have hpoint : ∀ v : L,
      (if Algebra.trace (ZMod 3) L v = 2 then (3 : ℂ) else 0) =
        1 + psi 2 * psi (-Algebra.trace (ZMod 3) L v) +
          psi 1 * psi (Algebra.trace (ZMod 3) L v) := by
    intro v
    have h1 : (2 : ZMod 3) - Algebra.trace (ZMod 3) L v =
        2 + (-Algebra.trace (ZMod 3) L v) := by ring
    have h2 : (2 : ZMod 3) * 2 - 2 * Algebra.trace (ZMod 3) L v =
        1 + Algebra.trace (ZMod 3) L v := by
      have h : ((2 : ZMod 3) * 2 - 2 * Algebra.trace (ZMod 3) L v) -
          (1 + Algebra.trace (ZMod 3) L v) = 0 := by
        have key : ((2 : ZMod 3) * 2 - 2 * Algebra.trace (ZMod 3) L v) -
            (1 + Algebra.trace (ZMod 3) L v) = 3 - 3 * Algebra.trace (ZMod 3) L v := by
          ring
        rw [key]
        have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
        rw [h3, zero_mul, sub_zero]
      exact sub_eq_zero.mp h
    have h := trace_indicator_three 2 v
    rw [h1, psi_add, h2, psi_add] at h
    simpa using h
  calc ∑ v ∈ traceFiberSet n 2, chiTilde (v * (v + algebraMap (ZMod 3) L c))
      = (1 / 3) * ∑ v ∈ traceFiberSet n 2,
          (3 : ℂ) * chiTilde (v * (v + algebraMap (ZMod 3) L c)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
    _ = (1 / 3) * ∑ v : L,
          (if Algebra.trace (ZMod 3) L v = 2 then (3 : ℂ) else 0) *
            chiTilde (v * (v + algebraMap (ZMod 3) L c)) := by
        congr 1
        unfold traceFiberSet
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro v _
        by_cases h : Algebra.trace (ZMod 3) L v = 2
        · have h' : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) v = 2 := h
          rw [if_pos h']
          rw [if_pos h]
        · have h' : ¬(Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) v = 2) := h
          rw [if_neg h']
          rw [if_neg h]
          ring
    _ = (1 / 3) * ∑ v : L,
          (1 + psi 2 * psi (-Algebra.trace (ZMod 3) L v) +
            psi 1 * psi (Algebra.trace (ZMod 3) L v)) *
            chiTilde (v * (v + algebraMap (ZMod 3) L c)) := by
        congr 1
        apply Finset.sum_congr rfl
        intro v _
        rw [hpoint v]
    _ = (1 / 3) * (∑ v : L, chiTilde (v * (v + algebraMap (ZMod 3) L c))
          + psi 2 * ∑ v : L, psi (-Algebra.trace (ZMod 3) L v) *
              chiTilde (v * (v + algebraMap (ZMod 3) L c))
          + psi 1 * ∑ v : L, psi (Algebra.trace (ZMod 3) L v) *
              chiTilde (v * (v + algebraMap (ZMod 3) L c))) := by
        congr 1
        rw [Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro v _
        ring
    _ = (1 / 3) * (quadTwistSum (n := n) c 0 + psi 2 * quadTwistSum (n := n) c (-1)
          + psi 1 * quadTwistSum (n := n) c 1) := by
        congr 1
        unfold quadTwistSum
        simp only [zero_mul, psi_zero, one_mul, neg_one_mul]
        try rfl
      _ = _ := rfl

/-- $\psi(1)+\psi(2)=-1$。 -/
theorem psi_one_add_two : psi (1 : ZMod 3) + psi 2 = (-1 : ℂ) := by
  have h := psi_sum_univ
  rw [sum_ZMod_three, psi_zero] at h
  linear_combination h

/-- $\psi(1)-\psi(2)$ 的平方为 $-3$。 -/
theorem psi_sub_sq : (psi (1 : ZMod 3) - psi 2) ^ 2 = (-3 : ℂ) := by
  rw [psi_one, psi_two]
  have h3 : omega3 ^ 3 = (1 : ℂ) := omega3_pow_three
  have hsum : omega3 + omega3 ^ 2 = (-1 : ℂ) := by
    simpa [psi_one, psi_two] using psi_one_add_two
  have h4 : omega3 ^ 4 = omega3 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ, h3, one_mul]
  calc (omega3 - omega3 ^ 2) ^ 2 = omega3 ^ 2 - 2 * omega3 ^ 3 + omega3 ^ 4 := by ring
    _ = omega3 ^ 2 - 2 + omega3 := by rw [h3, h4]; ring
    _ = -3 := by linear_combination hsum

/-- $\|\psi(1)-\psi(2)\|^2=3$。 -/
theorem norm_psi_sub_sq : ‖psi (1 : ZMod 3) - psi 2‖ ^ 2 = (3 : ℝ) := by
  have hsq := psi_sub_sq
  have h := congrArg Complex.normSq hsq
  rw [pow_two, Complex.normSq_mul] at h
  have hval : Complex.normSq (-3 : ℂ) = (3 : ℝ) ^ 2 := by
    rw [Complex.normSq_neg, Complex.normSq_apply]
    norm_num
  rw [hval] at h
  have hsq' : Complex.normSq (psi 1 - psi 2) ^ 2 = (3 : ℝ) ^ 2 := by
    rw [pow_two]
    exact h
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq') with h3 | h3
  · rw [← Complex.normSq_eq_norm_sq]
    exact h3
  · exfalso
    nlinarith [Complex.normSq_nonneg (psi 1 - psi 2)]

/-- $\|G\|^2=3^n$（$n$ 奇）。 -/
theorem norm_gaussSum_sq {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : 0 < n) (hodd : Odd n) :
    ‖gaussSum (n := n)‖ ^ 2 = (3 : ℝ) ^ n := by
  have h := gaussSum_sq_neg (n := n) hn hodd
  have h2 := congrArg Complex.normSq h
  rw [Complex.normSq_mul] at h2
  have hval : Complex.normSq (-(3 ^ n : ℂ)) = ((3 : ℝ) ^ n) ^ 2 := by
    rw [Complex.normSq_neg, complex_three_pow_cast, Complex.normSq_ofReal]
    ring
  rw [hval] at h2
  rw [pow_two] at h2
  have hsq' : Complex.normSq (gaussSum (n := n)) ^ 2 = ((3 : ℝ) ^ n) ^ 2 := by
    simpa [pow_two] using h2
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq') with h3 | h3
  · rw [← Complex.normSq_eq_norm_sq]
    exact h3
  · exfalso
    nlinarith [Complex.normSq_nonneg (gaussSum (n := n)),
      pow_pos (by norm_num : (0 : ℝ) < 3) n]

/-- $\|S_G\|^2=3^{n-1}$，其中 $S_G=\frac G3(\psi1-\psi2)$。 -/
theorem norm_gaussCorrection_sq {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) :
    ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖ ^ 2 = (3 : ℝ) ^ (n - 1) := by
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num : (0 : ℕ) < 3) k
  have hodd : Odd n := by
    rw [hn]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  rw [norm_mul, norm_div]
  have h3norm : ‖(3 : ℂ)‖ = 3 := by norm_num
  rw [h3norm, mul_pow, div_pow, norm_gaussSum_sq hnpos hodd, norm_psi_sub_sq]
  have hmain : (3 : ℝ) ^ n / 3 ^ 2 * 3 = (3 : ℝ) ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))).symm
    conv_lhs => rw [hn1, pow_succ]
    field_simp
  exact hmain

/-- $\|S_G\|=\sqrt{3^{n-1}}$。 -/
theorem norm_gaussCorrection {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) :
    ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖ = Real.sqrt ((3 : ℝ) ^ (n - 1)) := by
  have hsq := norm_gaussCorrection_sq hk hn
  calc ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖
      = Real.sqrt (‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((3 : ℝ) ^ (n - 1)) := by rw [hsq]

/-- 特征三恒等式 $\beta(\beta-1)(\beta-2)=\beta^3-\beta$。 -/
theorem beta_mul_three_eq {n : ℕ} [NeZero n] (β : L3 n) :
    β * (β - 1) * (β - 2) = β ^ 3 - β := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  have h3 : ((3 : ℕ) : L3 n) = 0 := CharP.cast_eq_zero (L3 n) 3
  calc β * (β - 1) * (β - 2) = β ^ 3 - 3 * β ^ 2 + 2 * β := by ring
    _ = β ^ 3 - β := by linear_combination (β - β ^ 2) * h3

/-- $D\beta=\beta^3-\beta$。 -/
def frobDiff {n : ℕ} [NeZero n] (β : L3 n) : L3 n := β ^ 3 - β

/-- 对偶算子 $D^*s=s^{3^{n-1}}-s$。 -/
def frobDiffAdj {n : ℕ} [NeZero n] (s : L3 n) : L3 n := s ^ (3 ^ (n - 1)) - s

/-- 对偶恒等式：$\operatorname{Tr}(s\,D\beta)=\operatorname{Tr}(D^*s\,\beta)$。 -/
theorem trace_mul_frobDiff {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : 0 < n) (s β : L3 n) :
    Algebra.trace (ZMod 3) (L3 n) (s * frobDiff β) =
      Algebra.trace (ZMod 3) (L3 n) (frobDiffAdj s * β) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hs : s ^ (3 ^ n) = s := by
    have h := FiniteField.pow_card s
    rwa [card_extension_zmod3] at h
  have hL : (s ^ (3 ^ (n - 1)) * β) ^ 3 = s * β ^ 3 := by
    rw [mul_pow]
    congr 1
    rw [← pow_mul]
    have hexp : 3 ^ (n - 1) * 3 = 3 ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
    rw [hexp, hs]
  calc Algebra.trace (ZMod 3) (L3 n) (s * frobDiff β)
      = Algebra.trace (ZMod 3) (L3 n) (s * (β ^ 3 - β)) := by rw [frobDiff]
    _ = Algebra.trace (ZMod 3) (L3 n) (s * β ^ 3 - s * β) := by rw [mul_sub]
    _ = Algebra.trace (ZMod 3) (L3 n) (s * β ^ 3) -
        Algebra.trace (ZMod 3) (L3 n) (s * β) := by rw [map_sub]
    _ = Algebra.trace (ZMod 3) (L3 n) ((s ^ (3 ^ (n - 1)) * β) ^ 3) -
        Algebra.trace (ZMod 3) (L3 n) (s * β) := by rw [hL]
    _ = Algebra.trace (ZMod 3) (L3 n) (s ^ (3 ^ (n - 1)) * β) -
        Algebra.trace (ZMod 3) (L3 n) (s * β) := by
          rw [trace_frobenius_three hn]
    _ = Algebra.trace (ZMod 3) (L3 n) (s ^ (3 ^ (n - 1)) * β - s * β) := by
          rw [map_sub]
    _ = Algebra.trace (ZMod 3) (L3 n) (frobDiffAdj s * β) := by
          rw [frobDiffAdj, sub_mul]

/-- 迹 $1$ 超平面上的加性特征和（$c\in\mathbb F_3$）：
$\sum_{\operatorname{Tr}\beta=1}\psi(\operatorname{Tr}(c\beta))=3^{n-1}\psi(c)$。 -/
theorem sum_traceOne_psi_algebraMap {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (a : ZMod 3) :
    ∑ β ∈ traceOneSet n,
        psi (Algebra.trace (ZMod 3) (L3 n) (algebraMap (ZMod 3) (L3 n) a * β)) =
      (3 ^ (n - 1) : ℂ) * psi a := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hnpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hconst : ∀ β ∈ traceOneSet n,
      psi (Algebra.trace (ZMod 3) (L3 n) (algebraMap (ZMod 3) (L3 n) a * β)) = psi a := by
    intro β hβ
    rw [mem_traceOneSet] at hβ
    rw [trace_algebraMap_mul, hβ, mul_one]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_traceOneSet hnpos]
  norm_cast

/-- 迹 $1$ 超平面上的加性特征和（$c\notin\mathbb F_3$）为零。 -/
theorem sum_traceOne_psi_eq_zero {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (c : L3 n) (hc : c ∉ Set.range (algebraMap (ZMod 3) (L3 n))) :
    ∑ β ∈ traceOneSet n,
        psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) = 0 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hset : traceOneSet n =
      (Finset.univ : Finset (L3 n)).filter
        (fun β => Algebra.trace (ZMod 3) (L3 n) β = 1) := by
    ext β
    simp [mem_traceOneSet]
  have hmain : (3 : ℂ) * ∑ β ∈ traceOneSet n,
        psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) =
      ∑ β : L3 n, (1 + psi (1 - Algebra.trace (ZMod 3) (L3 n) β) +
        psi (2 - 2 * Algebra.trace (ZMod 3) (L3 n) β)) *
        psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) := by
    rw [hset, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    rw [show (3 : ℂ) * (if Algebra.trace (ZMod 3) (L3 n) β = 1 then
        psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) else 0) =
        (if Algebra.trace (ZMod 3) (L3 n) β = 1 then (3 : ℂ) else 0) *
          psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) by split_ifs <;> simp]
    rw [trace_indicator_three (1 : ZMod 3) β]
    ring
  have h0 : ∑ β : L3 n, psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) = 0 := by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact absurd ⟨0, by simp⟩ hc
    · exact sum_psi_trace_mul_ne c hc0
  have h1 : ∑ β : L3 n,
      psi (1 - Algebra.trace (ZMod 3) (L3 n) β) *
        psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) = 0 := by
    have hc1 : c - 1 ≠ 0 := by
      intro h
      exact hc ⟨1, by rw [map_one]; exact (sub_eq_zero.mp h).symm⟩
    have hpoint : ∀ β : L3 n,
        psi (1 - Algebra.trace (ZMod 3) (L3 n) β) *
          psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) =
        psi 1 * psi (Algebra.trace (ZMod 3) (L3 n) ((c - 1) * β)) := by
      intro β
      rw [← psi_add, ← psi_add]
      congr 1
      have htr : Algebra.trace (ZMod 3) (L3 n) ((c - 1) * β) =
          Algebra.trace (ZMod 3) (L3 n) (c * β) -
            Algebra.trace (ZMod 3) (L3 n) β := by
        rw [← map_sub]
        congr 1
        ring
      rw [htr]
      ring
    simp_rw [hpoint]
    rw [← Finset.mul_sum, sum_psi_trace_mul_ne (c - 1) hc1, mul_zero]
  have h2 : ∑ β : L3 n,
      psi (2 - 2 * Algebra.trace (ZMod 3) (L3 n) β) *
        psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) = 0 := by
    have hc2 : c - 2 ≠ 0 := by
      intro h
      refine hc ⟨2, ?_⟩
      rw [map_ofNat]
      exact (sub_eq_zero.mp h).symm
    have hpoint : ∀ β : L3 n,
        psi (2 - 2 * Algebra.trace (ZMod 3) (L3 n) β) *
          psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) =
        psi 2 * psi (Algebra.trace (ZMod 3) (L3 n) ((c - 2) * β)) := by
      intro β
      rw [← psi_add, ← psi_add]
      congr 1
      have htr : Algebra.trace (ZMod 3) (L3 n) ((c - 2) * β) =
          Algebra.trace (ZMod 3) (L3 n) (c * β) -
            2 * Algebra.trace (ZMod 3) (L3 n) β := by
        rw [show (c - 2) * β = c * β - (2 : L3 n) * β by ring, map_sub]
        congr 1
        rw [show (2 : L3 n) = algebraMap (ZMod 3) (L3 n) 2 by rw [map_ofNat],
          trace_algebraMap_mul]
      rw [htr]
      ring
    simp_rw [hpoint]
    rw [← Finset.mul_sum, sum_psi_trace_mul_ne (c - 2) hc2, mul_zero]
  have hzero : (3 : ℂ) * ∑ β ∈ traceOneSet n,
      psi (Algebra.trace (ZMod 3) (L3 n) (c * β)) = 0 := by
    rw [hmain]
    simp_rw [add_mul, one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, h1, h2]
    ring
  exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)

/-- **Fourier 反演**：$\tilde\chi(y)=\frac1G\sum_s\psi(\operatorname{Tr}(sy))\tilde\chi(s)$。 -/
theorem chiTilde_eq_gauss_inv {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : 0 < n) (hodd : Odd n) (y : L3 n) :
    chiTilde y = (gaussSum (n := n))⁻¹ *
      ∑ s : L3 n, psi (Algebra.trace (ZMod 3) (L3 n) (y * s)) * chiTilde s := by
  have hG : gaussSum (n := n) ≠ 0 := by
    intro h0
    have hsq := gaussSum_sq_neg (n := n) hn hodd
    rw [h0, zero_mul] at hsq
    have h3 : ((3 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    exact h3 (neg_eq_zero.mp hsq.symm)
  rcases eq_or_ne y 0 with rfl | hy
  · rw [chiTilde_zero]
    have hsum : (∑ s : L3 n,
        psi (Algebra.trace (ZMod 3) (L3 n) ((0 : L3 n) * s)) * chiTilde s) = 0 := by
      simp_rw [zero_mul, map_zero, psi_zero, one_mul]
      exact sum_chiTilde_eq_zero hn
    rw [hsum, mul_zero]
  · rw [gaussSum_scale y hy]
    rw [mul_comm (chiTilde y) (gaussSum (n := n)), ← mul_assoc,
      inv_mul_cancel₀ hG, one_mul]

/-- 伴随换元后的迹 $1$ 超平面加性特征和。 -/
theorem sum_traceOne_psi_frobDiff_mul {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : 0 < n) (s : L3 n) :
    (∑ β ∈ traceOneSet n,
        psi (Algebra.trace (ZMod 3) (L3 n) (frobDiff β * s))) =
      ∑ β ∈ traceOneSet n,
        psi (Algebra.trace (ZMod 3) (L3 n) (frobDiffAdj s * β)) := by
  apply Finset.sum_congr rfl
  intro β _
  rw [show frobDiff β * s = s * frobDiff β by ring, trace_mul_frobDiff hn s β]

/-- 该内层和按 $D^*s\in\mathbb F_3$ 与否取 $3^{n-1}\psi(a)$ 或 $0$。 -/
theorem sum_traceOne_psi_frobDiff {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : 0 < n) (a : L3 n → ZMod 3)
    (ha : ∀ s, frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) →
      algebraMap (ZMod 3) (L3 n) (a s) = frobDiffAdj s) (s : L3 n) :
    (∑ β ∈ traceOneSet n,
        psi (Algebra.trace (ZMod 3) (L3 n) (frobDiff β * s))) =
      if h : frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) then
        (3 ^ (n - 1) : ℂ) * psi (a s) else 0 := by
  rw [sum_traceOne_psi_frobDiff_mul hn s]
  by_cases h : frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n))
  · rw [dif_pos h, ← ha s h]
    exact sum_traceOne_psi_algebraMap (n := n) (a s)
  · rw [dif_neg h]
    exact sum_traceOne_psi_eq_zero (frobDiffAdj s) h

/-- **$W$ 化为 $V$ 上的九项和**：
$W=\frac{3^{n-1}}G\sum_{s\in V}\tilde\chi(s)\psi(a_s)$，
其中 $V=\{s:D^*s\in\mathbb F_3\}$、$a_s$ 是 $D^*s$ 的底域代表。 -/
theorem tripleSum_eq_V_sum {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (a : L3 n → ZMod 3)
    (ha : ∀ s, frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) →
      algebraMap (ZMod 3) (L3 n) (a s) = frobDiffAdj s) :
    (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) =
      (3 ^ (n - 1) : ℂ) * (gaussSum (n := n))⁻¹ *
        ∑ s ∈ (Finset.univ.filter (fun s : L3 n =>
          frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)))),
          chiTilde s * psi (a s) := by
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num : (0 : ℕ) < 3) k
  have hodd : Odd n := by
    rw [hn]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  have hW : (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) =
      ∑ β ∈ traceOneSet n, chiTilde (frobDiff β) := by
    apply Finset.sum_congr rfl
    intro β _
    rw [beta_mul_three_eq, frobDiff]
  rw [hW]
  calc ∑ β ∈ traceOneSet n, chiTilde (frobDiff β)
      = ∑ β ∈ traceOneSet n, (gaussSum (n := n))⁻¹ *
          ∑ s : L3 n,
            psi (Algebra.trace (ZMod 3) (L3 n) (frobDiff β * s)) * chiTilde s := by
        apply Finset.sum_congr rfl
        intro β _
        exact chiTilde_eq_gauss_inv hnpos hodd (frobDiff β)
    _ = (gaussSum (n := n))⁻¹ *
          ∑ β ∈ traceOneSet n, ∑ s : L3 n,
            psi (Algebra.trace (ZMod 3) (L3 n) (frobDiff β * s)) * chiTilde s := by
        rw [Finset.mul_sum]
    _ = (gaussSum (n := n))⁻¹ *
          ∑ s : L3 n, ∑ β ∈ traceOneSet n,
            psi (Algebra.trace (ZMod 3) (L3 n) (frobDiff β * s)) * chiTilde s := by
        congr 1
        exact Finset.sum_comm
    _ = (gaussSum (n := n))⁻¹ *
          ∑ s : L3 n,
            (if h : frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) then
              (3 ^ (n - 1) : ℂ) * psi (a s) else 0) * chiTilde s := by
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.sum_mul, sum_traceOne_psi_frobDiff hnpos a ha s]
    _ = (gaussSum (n := n))⁻¹ *
          ((3 ^ (n - 1) : ℂ) *
            ∑ s ∈ (Finset.univ.filter (fun s : L3 n =>
              frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)))),
              chiTilde s * psi (a s)) := by
        congr 1
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        by_cases h : frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n))
        · simp [h]
          ring
        · simp [h]
    _ = (3 ^ (n - 1) : ℂ) * (gaussSum (n := n))⁻¹ *
          ∑ s ∈ (Finset.univ.filter (fun s : L3 n =>
            frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)))),
            chiTilde s * psi (a s) := by ring

/-- 无条件对称性：$U_{-l}(-c)=U_l(c)$（代换 $v\mapsto-v$）。 -/
theorem quadTwistSum_neg_c_neg_lambda {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (c l : ZMod 3) :
    quadTwistSum (n := n) (-c) (-l) = quadTwistSum (n := n) c l := by
  classical
  let e : Equiv (L3 n) (L3 n) :=
    { toFun := fun v => -v
      invFun := fun v => -v
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  unfold quadTwistSum
  rw [← Equiv.sum_comp e (fun v => psi ((-l) * Algebra.trace (ZMod 3) (L3 n) v) *
      chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) (-c))))]
  apply Finset.sum_congr rfl
  intro u _
  have htr : Algebra.trace (ZMod 3) (L3 n) (e u) = -Algebra.trace (ZMod 3) (L3 n) u := by
    show Algebra.trace (ZMod 3) (L3 n) (-u) = _
    rw [map_neg]
  have harg : e u * (e u + algebraMap (ZMod 3) (L3 n) (-c)) =
      u * (u + algebraMap (ZMod 3) (L3 n) c) := by
    show (-u) * (-u + algebraMap (ZMod 3) (L3 n) (-c)) = _
    rw [map_neg]
    ring
  rw [htr, harg]
  congr 1
  ring

/-- $3\mid n$ 时扭向和关于 $\lambda$ 对称：$U_{-l}(c)=U_l(c)$。 -/
theorem quadTwistSum_neg_lambda_of_three_dvd {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (c l : ZMod 3) :
    quadTwistSum (n := n) c (-l) = quadTwistSum (n := n) c l := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have h3 : 3 ∣ n := three_dvd_of_eq_three_pow hk hn
  let e : Equiv (L3 n) (L3 n) :=
    { toFun := fun v => -v - algebraMap (ZMod 3) (L3 n) c
      invFun := fun v => -v - algebraMap (ZMod 3) (L3 n) c
      left_inv := fun v => by dsimp; ring
      right_inv := fun v => by dsimp; ring }
  unfold quadTwistSum
  rw [← Equiv.sum_comp e (fun v => psi ((-l) * Algebra.trace (ZMod 3) (L3 n) v) *
      chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) c)))]
  apply Finset.sum_congr rfl
  intro u _
  have htr : Algebra.trace (ZMod 3) (L3 n) (e u) = -Algebra.trace (ZMod 3) (L3 n) u := by
    show Algebra.trace (ZMod 3) (L3 n)
        (-u - algebraMap (ZMod 3) (L3 n) c) = _
    rw [map_sub, map_neg, trace_algebraMap_eq_zero_of_three_dvd h3 c]
    ring
  have harg : e u * (e u + algebraMap (ZMod 3) (L3 n) c) =
      u * (u + algebraMap (ZMod 3) (L3 n) c) := by
    show (-u - algebraMap (ZMod 3) (L3 n) c) *
        (-u - algebraMap (ZMod 3) (L3 n) c + algebraMap (ZMod 3) (L3 n) c) = _
    ring
  rw [htr, harg]
  congr 1
  ring

/-- $3\mid n$ 时扭向和关于 $c$ 对称：$U_l(-c)=U_l(c)$。 -/
theorem quadTwistSum_neg_c_of_three_dvd {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (c l : ZMod 3) :
    quadTwistSum (n := n) (-c) l = quadTwistSum (n := n) c l := by
  have h1 : quadTwistSum (n := n) (-c) l = quadTwistSum (n := n) (-c) (-l) := by
    simpa using quadTwistSum_neg_lambda_of_three_dvd hk hn (-c) (-l)
  rw [h1, quadTwistSum_neg_c_neg_lambda]

/-- $U_l(2)=U_l(1)$（由关于 $c$ 的偶性）。 -/
theorem quadTwistSum_two_eq_one {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (l : ZMod 3) :
    quadTwistSum (n := n) 2 l = quadTwistSum (n := n) 1 l := by
  rw [two_eq_neg_one_zmod3, quadTwistSum_neg_c_of_three_dvd hk hn 1 l]

/-- **配对和的闭式**：$3\mid n$、$c\ne0$ 时
$T_{ab}=\sum_{\operatorname{Tr}v=2}\tilde\chi(v(v+c))=-(1+U_1(c))/3$。 -/
theorem pairSum_trace_decomp_even {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (c : ZMod 3) (hc : c ≠ 0) :
    (∑ v ∈ traceFiberSet n 2, chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) c))) =
      -((1 + quadTwistSum (n := n) c 1) / 3) := by
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num : (0 : ℕ) < 3) k
  rw [pairSum_trace_decomp,
    quadTwistSum_neg_lambda_of_three_dvd hk hn c 1,
    quadTwistSum_zero hnpos c hc]
  have h1 : psi (1 : ZMod 3) = -1 - psi 2 := by
    linear_combination psi_one_add_two
  rw [h1]
  ring

/-- $3\mid n$ 时迹 $2$ 纤维上的平移不改变二次特征和。 -/
theorem traceFiber_chi_shift {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (c : ZMod 3) :
    (∑ v ∈ traceFiberSet n 2, chiTilde (v + algebraMap (ZMod 3) (L3 n) c)) =
      ∑ v ∈ traceFiberSet n 2, chiTilde v := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have h3 : 3 ∣ n := three_dvd_of_eq_three_pow hk hn
  refine Finset.sum_bij' (fun v _ => v + algebraMap (ZMod 3) (L3 n) c)
    (fun w _ => w - algebraMap (ZMod 3) (L3 n) c) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    have htr : Algebra.trace (ZMod 3) (L3 n) v = 2 := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, trace_algebraMap_eq_zero_of_three_dvd h3 c, htr, add_zero]
  · intro w hw
    have htr : Algebra.trace (ZMod 3) (L3 n) w = 2 := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_sub, trace_algebraMap_eq_zero_of_three_dvd h3 c, htr, sub_zero]
  · intro v _
    ring
  · intro w _
    ring
  · intro v _
    rfl

/-- **两个线性坏集交集的闭式**（$3\mid n$、$a\ne b$、$H(a)H(b)\ne0$）：
$4|B_a\cap B_b|=3^{n-1}+(\eta_a+\eta_b)S+\eta_a\eta_b\cdot(-(1+U)/3)$，
其中 $S=\sum_{\operatorname{Tr}v=2}\tilde\chi(v)$、$U=U_1(a-b)$。 -/
theorem card_linearBadSet_inter_closed {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k)
    (H : (ZMod 3)[X]) (a b : ZMod 3) (hab : a ≠ b)
    (ha : H.eval a ≠ 0) (hb : H.eval b ≠ 0) :
    (4 : ℂ) * ((linearBadSet (n := n) H a ∩ linearBadSet H b).card : ℂ) =
      (3 ^ (n - 1) : ℂ)
        + (eta (H.eval a) + eta (H.eval b)) *
            (∑ v ∈ traceFiberSet n 2, chiTilde v)
        + eta (H.eval a) * eta (H.eval b) *
            (-((1 + quadTwistSum (n := n) (a - b) 1) / 3)) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hc : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hmain := card_linearBadSet_inter_decomp hk hn H a b hab ha hb
  have hshift := traceFiber_chi_shift hk hn (a - b)
  have hpair := pairSum_trace_decomp_even hk hn (a - b) hc
  rw [hmain, hshift, hpair]
  ring

/-- 迹 $1$ 集上的单点平移和等于迹 $2$ 纤维上的二次特征和。 -/
theorem sum_traceOne_shift_chi {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (a : ZMod 3) :
    (∑ β ∈ traceOneSet n, chiTilde (algebraMap (ZMod 3) (L3 n) a - β)) =
      ∑ v ∈ traceFiberSet n 2, chiTilde v := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have h3 : 3 ∣ n := three_dvd_of_eq_three_pow hk hn
  refine Finset.sum_bij' (fun β _ => algebraMap (ZMod 3) (L3 n) a - β)
    (fun v _ => algebraMap (ZMod 3) (L3 n) a - v) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    have htr : Algebra.trace (ZMod 3) (L3 n) β = 1 := mem_traceOneSet β |>.mp hβ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_sub, trace_algebraMap_eq_zero_of_three_dvd h3 a, htr]
    exact zero_sub_one_zmod3
  · intro v hv
    have htr : Algebra.trace (ZMod 3) (L3 n) v = 2 := (Finset.mem_filter.mp hv).2
    rw [mem_traceOneSet]
    rw [map_sub, trace_algebraMap_eq_zero_of_three_dvd h3 a, htr]
    exact zero_sub_two_zmod3
  · intro β _
    ring
  · intro v _
    ring
  · intro β _
    rfl

/-- 迹 $1$ 集上的配对和等于迹 $2$ 纤维上的配对和：
$\sum_{\operatorname{Tr}\beta=1}\tilde\chi((a-\beta)(b-\beta))=-(1+U_1(b-a))/3$。 -/
theorem sum_traceOne_pair_chi {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (a b : ZMod 3) (hab : a ≠ b) :
    (∑ β ∈ traceOneSet n,
        chiTilde ((algebraMap (ZMod 3) (L3 n) a - β) *
          (algebraMap (ZMod 3) (L3 n) b - β))) =
      -((1 + quadTwistSum (n := n) (b - a) 1) / 3) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have h3 : 3 ∣ n := three_dvd_of_eq_three_pow hk hn
  have hc : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hbij : (∑ β ∈ traceOneSet n,
        chiTilde ((algebraMap (ZMod 3) (L3 n) a - β) *
          (algebraMap (ZMod 3) (L3 n) b - β))) =
      ∑ v ∈ traceFiberSet n 2,
        chiTilde (v * (v + algebraMap (ZMod 3) (L3 n) (b - a))) := by
    refine Finset.sum_bij' (fun β _ => algebraMap (ZMod 3) (L3 n) a - β)
      (fun v _ => algebraMap (ZMod 3) (L3 n) a - v) ?_ ?_ ?_ ?_ ?_
    · intro β hβ
      have htr : Algebra.trace (ZMod 3) (L3 n) β = 1 := mem_traceOneSet β |>.mp hβ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, trace_algebraMap_eq_zero_of_three_dvd h3 a, htr]
      exact zero_sub_one_zmod3
    · intro v hv
      have htr : Algebra.trace (ZMod 3) (L3 n) v = 2 := (Finset.mem_filter.mp hv).2
      rw [mem_traceOneSet]
      rw [map_sub, trace_algebraMap_eq_zero_of_three_dvd h3 a, htr]
      exact zero_sub_two_zmod3
    · intro β _
      ring
    · intro v _
      ring
    · intro β _
      have harg : (algebraMap (ZMod 3) (L3 n) a - β) +
          algebraMap (ZMod 3) (L3 n) (b - a) = algebraMap (ZMod 3) (L3 n) b - β := by
        rw [map_sub]
        ring
      rw [harg]
  rw [hbij, pairSum_trace_decomp_even hk hn (b - a) hc]

/-- 三个底域点的特征乘积：$(0-\beta)(1-\beta)(2-\beta)=-\beta(\beta-1)(\beta-2)$。 -/
theorem prod_three_base_sub {n : ℕ} [NeZero n]
    (β : L3 n) :
    (algebraMap (ZMod 3) (L3 n) 0 - β) * (algebraMap (ZMod 3) (L3 n) 1 - β) *
      (algebraMap (ZMod 3) (L3 n) 2 - β) = -(β * (β - 1) * (β - 2)) := by
  have h2 : algebraMap (ZMod 3) (L3 n) 2 = (2 : L3 n) :=
    map_natCast (algebraMap (ZMod 3) (L3 n)) 2
  rw [map_zero, map_one, h2]
  ring

/-- $n$ 奇时 $\tilde\chi(-x)=-\tilde\chi(x)$。 -/
theorem chiTilde_neg_of_odd {n : ℕ} [NeZero n] (hodd : Odd n) (x : L3 n) :
    chiTilde (-x) = -chiTilde x := by
  rw [show -x = (-1) * x by ring, chiTilde_mul, chiTilde_neg_one_of_odd hodd]
  ring

/-- 迹 $2$ 纤维上的二次特征和等于高斯和修正项：
$S=\sum_{\operatorname{Tr}v=2}\tilde\chi(v)=\frac G3(\psi1-\psi2)$。 -/
theorem traceFiber_chi_eq_gauss {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) :
    (∑ v ∈ traceFiberSet n 2, chiTilde v) =
      (gaussSum (n := n)) / 3 * (psi 1 - psi 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num : (0 : ℕ) < 3) k
  have hodd : Odd n := by
    rw [hn]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  have h := traceFiber_chiSum_eq (n := n) hnpos hodd 2 (0 : L3 n)
  rw [show (Finset.univ.filter (fun β : L3 n =>
      Algebra.trace (ZMod 3) (L3 n) β = 2)) = traceFiberSet n 2 from rfl] at h
  simp only [zero_sub, sub_zero, map_zero, mul_zero] at h
  rw [show (2 : ZMod 3) * 2 = 1 from two_mul_two_zmod3] at h
  have hsum : (∑ β ∈ traceFiberSet n 2, chiTilde (-β)) =
      -(∑ β ∈ traceFiberSet n 2, chiTilde β) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro β _
    exact chiTilde_neg_of_odd hodd β
  rw [hsum] at h
  linear_combination -h

/-- 线性坏集并集闭式中的修正项。 -/
noncomputable def linearBadUnionCorrection {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (H : (ZMod 3)[X]) : ℂ :=
  (eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)) *
    (((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2
      - 3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8)
  - (eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
      eta (H.eval 1) * eta (H.eval 2)) *
      (-((1 + quadTwistSum (n := n) 1 1) / 3)) / 8
  - eta (H.eval 0) * eta (H.eval 1) * eta (H.eval 2) *
      (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) / 8

/-- 并集修正项在代入 $S=S_G$ 后的简化形式。 -/
theorem linearBadUnionCorrection_eq {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (H : (ZMod 3)[X]) :
    linearBadUnionCorrection (n := n) H =
      (eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)) *
          ((gaussSum (n := n)) / 3 * (psi 1 - psi 2) / 8)
        - (eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
            eta (H.eval 1) * eta (H.eval 2)) *
            (-((1 + quadTwistSum (n := n) 1 1) / 3)) / 8
        - eta (H.eval 0) * eta (H.eval 1) * eta (H.eval 2) *
            (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) / 8 := by
  unfold linearBadUnionCorrection
  rw [traceFiber_chi_eq_gauss hk hn]
  ring

/-- **三点交集的精确分解**：$8|B_0\cap B_1\cap B_2|$ 等于
$3^{n-1}+(\eta_0+\eta_1+\eta_2)S+(\eta_0\eta_1+\eta_0\eta_2+\eta_1\eta_2)T-\eta_0\eta_1\eta_2 W$，
其中 $S=\sum_{\operatorname{Tr}v=2}\tilde\chi(v)$、$T=-(1+U_1(1))/3$、
$W=\sum_{\operatorname{Tr}\beta=1}\tilde\chi(\beta(\beta-1)(\beta-2))$。 -/
theorem card_tripleBadSet_decomp {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (H : (ZMod 3)[X])
    (h0 : H.eval 0 ≠ 0) (h1 : H.eval 1 ≠ 0) (h2 : H.eval 2 ≠ 0) :
    (8 : ℂ) * ((linearBadSet (n := n) H 0 ∩ linearBadSet H 1 ∩
        linearBadSet H 2).card : ℂ) =
      (3 ^ (n - 1) : ℂ)
        + (eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)) *
            (∑ v ∈ traceFiberSet n 2, chiTilde v)
        + (eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
            eta (H.eval 1) * eta (H.eval 2)) *
            (-((1 + quadTwistSum (n := n) 1 1) / 3))
        - eta (H.eval 0) * eta (H.eval 1) * eta (H.eval 2) *
            (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have h3 : 3 ∣ n := three_dvd_of_eq_three_pow hk hn
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num : (0 : ℕ) < 3) k
  have hodd : Odd n := by
    rw [hn]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  have hset : linearBadSet (n := n) H 0 ∩ linearBadSet H 1 ∩ linearBadSet H 2 =
      (traceOneSet n).filter fun β =>
        (X - C 0 ∣ H ^ 3 - minpoly (ZMod 3) β) ∧
        (X - C 1 ∣ H ^ 3 - minpoly (ZMod 3) β) ∧
        (X - C 2 ∣ H ^ 3 - minpoly (ZMod 3) β) := by
    ext β
    simp only [linearBadSet, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨ht, d0⟩, _, d1⟩, _, d2⟩
      exact ⟨ht, d0, d1, d2⟩
    · rintro ⟨ht, d0, d1, d2⟩
      exact ⟨⟨⟨ht, d0⟩, ht, d1⟩, ht, d2⟩
  rw [hset]
  have hbool : ∀ (A B C : Prop),
      (if A ∧ B ∧ C then (1 : ℂ) else 0) =
        (if A then (1 : ℂ) else 0) * (if B then (1 : ℂ) else 0) *
          (if C then (1 : ℂ) else 0) := by
    intro A B C
    by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]
  have hcard : (((traceOneSet n).filter fun β =>
      (X - C 0 ∣ H ^ 3 - minpoly (ZMod 3) β) ∧
      (X - C 1 ∣ H ^ 3 - minpoly (ZMod 3) β) ∧
      (X - C 2 ∣ H ^ 3 - minpoly (ZMod 3) β)).card : ℂ) =
      ∑ β ∈ traceOneSet n,
        (if X - C 0 ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) *
        (if X - C 1 ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) *
        (if X - C 2 ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) := by
    rw [Finset.card_eq_sum_ones]
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro β hβ
    exact hbool _ _ _
  rw [hcard]
  have hpoint : ∀ β ∈ traceOneSet n,
      (if X - C 0 ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) *
      (if X - C 1 ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) *
      (if X - C 2 ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) =
      (1 / 8) * ((1 + eta (H.eval 0) * chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β)) *
        (1 + eta (H.eval 1) * chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β)) *
        (1 + eta (H.eval 2) * chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β))) := by
    intro β hβ
    have htr : Algebra.trace (ZMod 3) (L3 n) β = 1 := mem_traceOneSet β |>.mp hβ
    have hne : ∀ a : ZMod 3, algebraMap (ZMod 3) (L3 n) a - β ≠ 0 := by
      intro a hzero
      have ht := congrArg (Algebra.trace (ZMod 3) (L3 n)) hzero
      rw [map_sub, trace_algebraMap_eq_zero_of_three_dvd h3 a, map_zero, htr] at ht
      rw [zero_sub_one_zmod3] at ht
      exact two_ne_zero_zmod3 ht
    have hind : ∀ (a : ZMod 3), H.eval a ≠ 0 →
        (if X - C a ∣ H ^ 3 - minpoly (ZMod 3) β then (1 : ℂ) else 0) =
          (1 + eta (H.eval a) * chiTilde (algebraMap (ZMod 3) (L3 n) a - β)) / 2 := by
      intro a ha
      by_cases hd : X - C a ∣ H ^ 3 - minpoly (ZMod 3) β
      · rw [if_pos hd]
        have hchi : chiTilde (algebraMap (ZMod 3) (L3 n) a - β) = eta (H.eval a) :=
          (mem_linearBadSet_iff_chiTilde hk hn H a ha β hβ).mp hd
        rw [hchi]
        rcases eta_ne_zero_eq_one_or_neg_one ha with e | e <;> rw [e] <;> norm_num
      · rw [if_neg hd]
        have hchi_ne : chiTilde (algebraMap (ZMod 3) (L3 n) a - β) ≠ eta (H.eval a) := by
          intro hh
          exact hd ((mem_linearBadSet_iff_chiTilde hk hn H a ha β hβ).mpr hh)
        have hprod : eta (H.eval a) * chiTilde (algebraMap (ZMod 3) (L3 n) a - β) = -1 := by
          rcases eta_ne_zero_eq_one_or_neg_one ha with e | e <;>
            rcases chiTilde_ne_zero_eq_one_or_neg_one _ (hne a) with c | c
          · exact absurd (by rw [c, e]) hchi_ne
          · rw [e, c]; norm_num
          · rw [e, c]; norm_num
          · exact absurd (by rw [c, e]) hchi_ne
        rw [hprod]
        ring
    rw [hind 0 h0, hind 1 h1, hind 2 h2]
    ring
  trans (∑ β ∈ traceOneSet n,
      (1 + eta (H.eval 0) * chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β)) *
      (1 + eta (H.eval 1) * chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β)) *
      (1 + eta (H.eval 2) * chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β)))
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [hpoint β hβ]
    ring
  · have hExpand : ∀ β ∈ traceOneSet n,
        (1 + eta (H.eval 0) * chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β)) *
        (1 + eta (H.eval 1) * chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β)) *
        (1 + eta (H.eval 2) * chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β)) =
        1
          + eta (H.eval 0) * chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β)
          + eta (H.eval 1) * chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β)
          + eta (H.eval 2) * chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β)
          + (eta (H.eval 0) * eta (H.eval 1)) *
              (chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β) *
                chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β))
          + (eta (H.eval 0) * eta (H.eval 2)) *
              (chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β) *
                chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β))
          + (eta (H.eval 1) * eta (H.eval 2)) *
              (chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β) *
                chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β))
          + (eta (H.eval 0) * eta (H.eval 1) * eta (H.eval 2)) *
              (chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β) *
                chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β) *
                chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β)) := by
      intro β _
      ring
    conv_lhs =>
      rw [Finset.sum_congr rfl hExpand]
      simp only [Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
    have hSingle : ∀ a : ZMod 3,
        (∑ β ∈ traceOneSet n, chiTilde (algebraMap (ZMod 3) (L3 n) a - β)) =
          ∑ v ∈ traceFiberSet n 2, chiTilde v :=
      fun a => sum_traceOne_shift_chi hk hn a
    have hPair : ∀ a b : ZMod 3, a ≠ b →
        (∑ β ∈ traceOneSet n, chiTilde (algebraMap (ZMod 3) (L3 n) a - β) *
          chiTilde (algebraMap (ZMod 3) (L3 n) b - β)) =
          -((1 + quadTwistSum (n := n) (b - a) 1) / 3) := by
      intro a b hab
      rw [show (∑ β ∈ traceOneSet n, chiTilde (algebraMap (ZMod 3) (L3 n) a - β) *
            chiTilde (algebraMap (ZMod 3) (L3 n) b - β)) =
          ∑ β ∈ traceOneSet n, chiTilde ((algebraMap (ZMod 3) (L3 n) a - β) *
            (algebraMap (ZMod 3) (L3 n) b - β)) from by
        apply Finset.sum_congr rfl
        intro β _
        rw [chiTilde_mul]]
      exact sum_traceOne_pair_chi hk hn a b hab
    have hTriple : (∑ β ∈ traceOneSet n,
        chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β) *
          chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β) *
          chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β)) =
        -(∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) := by
      have hpt : ∀ β, chiTilde (algebraMap (ZMod 3) (L3 n) 0 - β) *
            chiTilde (algebraMap (ZMod 3) (L3 n) 1 - β) *
            chiTilde (algebraMap (ZMod 3) (L3 n) 2 - β) =
          -chiTilde (β * (β - 1) * (β - 2)) := by
        intro β
        rw [← chiTilde_mul, ← chiTilde_mul, prod_three_base_sub, chiTilde_neg_of_odd hodd]
      rw [Finset.sum_congr rfl (fun β _ => hpt β), Finset.sum_neg_distrib]
    have hsum1 : (∑ β ∈ traceOneSet n, (1 : ℂ)) = (3 ^ (n - 1) : ℂ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_traceOneSet hnpos]
      push_cast
      ring
    rw [hsum1, hSingle 0, hSingle 1, hSingle 2,
      hPair 0 1 zero_ne_one_zmod3, hPair 0 2 zero_ne_two_zmod3,
      hPair 1 2 one_ne_two_zmod3, one_sub_zero_zmod3, two_sub_zero_zmod3,
      two_sub_one_zmod3, quadTwistSum_two_eq_one hk hn 1, hTriple]
    ring

/-- **三个一次因子坏集并集的闭式**（$H(0)H(1)H(2)\ne0$）：
$|\cup|=\frac78 3^{n-1}+(\sum\eta)\bigl(\frac{S_G}{2}-\frac{3S}{8}\bigr)
-\frac{\sum_{a<b}\eta_a\eta_b}{8}T-\frac{\eta_0\eta_1\eta_2}{8}W$，
其中 $S_G=\frac G3(\psi1-\psi2)$、$S=\sum_{\operatorname{Tr}v=2}\tilde\chi(v)$、
$T=-(1+U_1(1))/3$、$W=\sum_{\operatorname{Tr}\beta=1}\tilde\chi(\beta(\beta-1)(\beta-2))$。 -/
theorem card_linearBadUnion_closed {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (H : (ZMod 3)[X])
    (h0 : H.eval 0 ≠ 0) (h1 : H.eval 1 ≠ 0) (h2 : H.eval 2 ≠ 0) :
    ((linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪ linearBadSet H 2).card : ℂ) =
      (7 / 8) * (3 ^ (n - 1) : ℂ)
        + (eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)) *
            (((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2
              - 3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8)
        - (eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
            eta (H.eval 1) * eta (H.eval 2)) *
            (-((1 + quadTwistSum (n := n) 1 1) / 3)) / 8
        - eta (H.eval 0) * eta (H.eval 1) * eta (H.eval 2) *
            (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) / 8 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have h3 : 3 ∣ n := three_dvd_of_eq_three_pow hk hn
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num : (0 : ℕ) < 3) k
  have hodd : Odd n := by
    rw [hn]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  have hsingle : ∀ a : ZMod 3, H.eval a ≠ 0 →
      ((linearBadSet (n := n) H a).card : ℂ) =
        ((3 ^ (n - 1) : ℂ) + eta (H.eval a) *
          ((gaussSum (n := n)) / 3 * (psi 1 - psi 2))) / 2 := by
    intro a ha
    have h := card_linearBadSet_closed_of_eval_ne_zero hk hn hnpos hodd H a ha
    rw [trace_algebraMap_eq_zero_of_three_dvd h3 a] at h
    simp only [mul_zero, sub_zero] at h
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)]
    linear_combination h
  have hpair01 : ((linearBadSet (n := n) H 0 ∩ linearBadSet H 1).card : ℂ) =
      ((3 ^ (n - 1) : ℂ) + (eta (H.eval 0) + eta (H.eval 1)) *
          (∑ v ∈ traceFiberSet n 2, chiTilde v)
        + eta (H.eval 0) * eta (H.eval 1) *
            (-((1 + quadTwistSum (n := n) 1 1) / 3))) / 4 := by
    have h := card_linearBadSet_inter_closed hk hn H 0 1 zero_ne_one_zmod3 h0 h1
    rw [zero_sub_one_zmod3, quadTwistSum_two_eq_one hk hn 1] at h
    rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)]
    linear_combination h
  have hpair02 : ((linearBadSet (n := n) H 0 ∩ linearBadSet H 2).card : ℂ) =
      ((3 ^ (n - 1) : ℂ) + (eta (H.eval 0) + eta (H.eval 2)) *
          (∑ v ∈ traceFiberSet n 2, chiTilde v)
        + eta (H.eval 0) * eta (H.eval 2) *
            (-((1 + quadTwistSum (n := n) 1 1) / 3))) / 4 := by
    have h := card_linearBadSet_inter_closed hk hn H 0 2 zero_ne_two_zmod3 h0 h2
    rw [zero_sub_two_zmod3] at h
    rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)]
    linear_combination h
  have hpair12 : ((linearBadSet (n := n) H 1 ∩ linearBadSet H 2).card : ℂ) =
      ((3 ^ (n - 1) : ℂ) + (eta (H.eval 1) + eta (H.eval 2)) *
          (∑ v ∈ traceFiberSet n 2, chiTilde v)
        + eta (H.eval 1) * eta (H.eval 2) *
            (-((1 + quadTwistSum (n := n) 1 1) / 3))) / 4 := by
    have h := card_linearBadSet_inter_closed hk hn H 1 2 one_ne_two_zmod3 h1 h2
    rw [one_sub_two_zmod3, quadTwistSum_two_eq_one hk hn 1] at h
    rw [eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)]
    linear_combination h
  have htriple : ((linearBadSet (n := n) H 0 ∩ linearBadSet H 1 ∩
      linearBadSet H 2).card : ℂ) =
      ((3 ^ (n - 1) : ℂ)
        + (eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)) *
            (∑ v ∈ traceFiberSet n 2, chiTilde v)
        + (eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
            eta (H.eval 1) * eta (H.eval 2)) *
            (-((1 + quadTwistSum (n := n) 1 1) / 3))
        - eta (H.eval 0) * eta (H.eval 1) * eta (H.eval 2) *
            (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2)))) / 8 := by
    have h := card_tripleBadSet_decomp hk hn H h0 h1 h2
    rw [eq_div_iff (by norm_num : (8 : ℂ) ≠ 0)]
    linear_combination h
  rw [card_linearBadUnion_inclusionExclusion H 0 1 2,
    hsingle 0 h0, hsingle 1 h1, hsingle 2 h2, hpair01, hpair02, hpair12, htriple]
  ring

/-- 并集闭式的紧凑形式。 -/
theorem card_linearBadUnion_closed' {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (H : (ZMod 3)[X])
    (h0 : H.eval 0 ≠ 0) (h1 : H.eval 1 ≠ 0) (h2 : H.eval 2 ≠ 0) :
    ((linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪ linearBadSet H 2).card : ℂ) =
      (7 / 8) * (3 ^ (n - 1) : ℂ) + linearBadUnionCorrection (n := n) H := by
  rw [card_linearBadUnion_closed hk hn H h0 h1 h2]
  congr 1
  unfold linearBadUnionCorrection
  ring

/-- **条件闭合**：只要显式修正项按平方根尺度受控，线性层即严格小于迹 $1$ 集。 -/
theorem card_linearBadUnion_lt_of_correction {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (H : (ZMod 3)[X])
    (h0 : H.eval 0 ≠ 0) (h1 : H.eval 1 ≠ 0) (h2 : H.eval 2 ≠ 0)
    (hcorr : ‖linearBadUnionCorrection (n := n) H‖ <
      (3 ^ (n - 1) : ℝ) / 8) :
    (linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪ linearBadSet H 2).card <
      (traceOneSet n).card := by
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num : (0 : ℕ) < 3) k
  have h := card_linearBadUnion_closed' hk hn H h0 h1 h2
  have h' : (((linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪
      linearBadSet H 2).card : ℝ) : ℂ) =
      (((7 / 8 : ℝ) * (3 ^ (n - 1) : ℝ) : ℝ) : ℂ) +
        linearBadUnionCorrection (n := n) H := by
    rw [show (((linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪
        linearBadSet H 2).card : ℝ) : ℂ) =
        ((linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪
          linearBadSet H 2).card : ℂ) from rfl]
    rw [h]
    congr 1
    push_cast
    ring
  have hre := congrArg Complex.re h'
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  have hlt : ((linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪
      linearBadSet H 2).card : ℝ) < (3 ^ (n - 1) : ℝ) := by
    rw [hre]
    have h1' : (linearBadUnionCorrection (n := n) H).re ≤
        ‖linearBadUnionCorrection (n := n) H‖ :=
      Complex.re_le_norm _
    nlinarith
  have hcard := card_traceOneSet (n := n) hnpos
  have hlt' : ((linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪
      linearBadSet H 2).card : ℝ) < ((traceOneSet n).card : ℝ) := by
    simpa [hcard] using hlt
  exact_mod_cast hlt'

/-- **从四条平方根界闭合线性层**：若 $S_G$、$S$、$T$、$W$ 的模都不超过 $B$，
且 $25B/8<3^{n-1}/8$，则三个一次因子坏集的并严格小于迹 $1$ 集。 -/
theorem card_linearBadUnion_lt_of_sum_bounds {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (H : (ZMod 3)[X])
    (h0 : H.eval 0 ≠ 0) (h1 : H.eval 1 ≠ 0) (h2 : H.eval 2 ≠ 0)
    (B : ℝ)
    (hSG : ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖ ≤ B)
    (hS : ‖∑ v ∈ traceFiberSet n 2, chiTilde v‖ ≤ B)
    (hT : ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖ ≤ B)
    (hW : ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ ≤ B)
    (hB : 25 * B / 8 < (3 ^ (n - 1) : ℝ) / 8) :
    (linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪ linearBadSet H 2).card <
      (traceOneSet n).card := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have heta : ∀ a : ZMod 3, H.eval a ≠ 0 → ‖eta (H.eval a)‖ ≤ 1 := by
    intro a ha
    rcases eta_ne_zero_eq_one_or_neg_one ha with e | e <;> simp [e]
  have hEtaSum : ‖eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)‖ ≤ 3 := by
    calc ‖eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)‖
        ≤ ‖eta (H.eval 0) + eta (H.eval 1)‖ + ‖eta (H.eval 2)‖ := norm_add_le _ _
      _ ≤ (‖eta (H.eval 0)‖ + ‖eta (H.eval 1)‖) + ‖eta (H.eval 2)‖ := by
          nlinarith [norm_add_le (eta (H.eval 0)) (eta (H.eval 1))]
      _ ≤ 3 := by nlinarith [heta 0 h0, heta 1 h1, heta 2 h2]
  have hetaPair : ∀ a b : ZMod 3, H.eval a ≠ 0 → H.eval b ≠ 0 →
      ‖eta (H.eval a) * eta (H.eval b)‖ ≤ 1 := by
    intro a b ha hb
    rw [norm_mul]
    exact mul_le_one₀ (heta a ha) (norm_nonneg _) (heta b hb)
  have hEtaPairSum : ‖eta (H.eval 0) * eta (H.eval 1) +
      eta (H.eval 0) * eta (H.eval 2) + eta (H.eval 1) * eta (H.eval 2)‖ ≤ 3 := by
    calc ‖eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
          eta (H.eval 1) * eta (H.eval 2)‖
        ≤ ‖eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2)‖ +
            ‖eta (H.eval 1) * eta (H.eval 2)‖ := norm_add_le _ _
      _ ≤ (‖eta (H.eval 0) * eta (H.eval 1)‖ +
            ‖eta (H.eval 0) * eta (H.eval 2)‖) + ‖eta (H.eval 1) * eta (H.eval 2)‖ := by
          nlinarith [norm_add_le (eta (H.eval 0) * eta (H.eval 1))
            (eta (H.eval 0) * eta (H.eval 2))]
      _ ≤ 3 := by
          nlinarith [hetaPair 0 1 h0 h1, hetaPair 0 2 h0 h2, hetaPair 1 2 h1 h2]
  have hcorr : ‖linearBadUnionCorrection (n := n) H‖ ≤ 25 * B / 8 := by
    unfold linearBadUnionCorrection
    set A : ℂ := (eta (H.eval 0) + eta (H.eval 1) + eta (H.eval 2)) *
      (((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2
        - 3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8) with hAdef
    set Bt : ℂ := (eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
      eta (H.eval 1) * eta (H.eval 2)) *
      (-((1 + quadTwistSum (n := n) 1 1) / 3)) / 8 with hBdef
    set C : ℂ := eta (H.eval 0) * eta (H.eval 1) * eta (H.eval 2) *
      (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) / 8 with hCdef
    have hA : ‖A‖ ≤ 21 * B / 8 := by
      rw [hAdef, norm_mul]
      have hinner : ‖((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2 -
          3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8‖ ≤ 7 * B / 8 := by
        have h1 : ‖((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2‖ ≤ B / 2 := by
          have hle : ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖ / 2 ≤ B / 2 := by
            nlinarith [hSG]
          calc ‖((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2‖
              = ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖ / 2 := by
                rw [norm_div]
                norm_num
            _ ≤ B / 2 := hle
        have h2 : ‖3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8‖ ≤ 3 * B / 8 := by
          have hle : 3 * ‖∑ v ∈ traceFiberSet n 2, chiTilde v‖ / 8 ≤ 3 * B / 8 := by
            nlinarith [hS]
          calc ‖3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8‖
              = 3 * ‖∑ v ∈ traceFiberSet n 2, chiTilde v‖ / 8 := by
                rw [norm_div, norm_mul]
                norm_num
            _ ≤ 3 * B / 8 := hle
        calc ‖((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2 -
              3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8‖
            ≤ ‖((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) / 2‖ +
              ‖3 * (∑ v ∈ traceFiberSet n 2, chiTilde v) / 8‖ := norm_sub_le _ _
          _ ≤ B / 2 + 3 * B / 8 := by nlinarith
          _ = 7 * B / 8 := by ring
      have := mul_le_mul hEtaSum hinner (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith
    have hBt : ‖Bt‖ ≤ 3 * B / 8 := by
      rw [hBdef, norm_div, norm_mul]
      have hprod : ‖eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
          eta (H.eval 1) * eta (H.eval 2)‖ *
            ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖ ≤ 3 * B := by
        exact mul_le_mul hEtaPairSum hT (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3)
      calc ‖eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
            eta (H.eval 1) * eta (H.eval 2)‖ *
            ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖ / ‖(8 : ℂ)‖
          = ‖eta (H.eval 0) * eta (H.eval 1) + eta (H.eval 0) * eta (H.eval 2) +
            eta (H.eval 1) * eta (H.eval 2)‖ *
            ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖ / 8 := by norm_num
        _ ≤ 3 * B / 8 := by nlinarith
    have hC : ‖C‖ ≤ B / 8 := by
      rw [hCdef, norm_div, norm_mul, norm_mul, norm_mul]
      have h012 : ‖eta (H.eval 0)‖ * ‖eta (H.eval 1)‖ * ‖eta (H.eval 2)‖ ≤ 1 := by
        have h01 : ‖eta (H.eval 0)‖ * ‖eta (H.eval 1)‖ ≤ 1 :=
          mul_le_one₀ (heta 0 h0) (norm_nonneg _) (heta 1 h1)
        exact mul_le_one₀ h01 (norm_nonneg _) (heta 2 h2)
      have hprod : ‖eta (H.eval 0)‖ * ‖eta (H.eval 1)‖ * ‖eta (H.eval 2)‖ *
          ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ ≤ B := by
        calc ‖eta (H.eval 0)‖ * ‖eta (H.eval 1)‖ * ‖eta (H.eval 2)‖ *
              ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖
            ≤ 1 * ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ := by
              exact mul_le_mul h012 (le_refl _) (norm_nonneg _) (by norm_num)
          _ = ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ := by ring
          _ ≤ B := hW
      calc ‖eta (H.eval 0)‖ * ‖eta (H.eval 1)‖ * ‖eta (H.eval 2)‖ *
            ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ / ‖(8 : ℂ)‖
          = ‖eta (H.eval 0)‖ * ‖eta (H.eval 1)‖ * ‖eta (H.eval 2)‖ *
            ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖ / 8 := by norm_num
        _ ≤ B / 8 := by nlinarith
    have hAB : ‖A - Bt‖ ≤ ‖A‖ + ‖Bt‖ := norm_sub_le _ _
    have hABC : ‖A - Bt - C‖ ≤ ‖A - Bt‖ + ‖C‖ := norm_sub_le _ _
    nlinarith [hAB, hABC, hA, hBt, hC]
  exact card_linearBadUnion_lt_of_correction hk hn H h0 h1 h2
    (lt_of_le_of_lt hcorr hB)

/-- **用最大模闭合线性层**：只需三条模的最大值满足 $25B/8<3^{n-1}/8$。 -/
theorem card_linearBadUnion_lt_of_max {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (H : (ZMod 3)[X])
    (h0 : H.eval 0 ≠ 0) (h1 : H.eval 1 ≠ 0) (h2 : H.eval 2 ≠ 0)
    (hmax : 25 * max ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖
        (max ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖
          ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖) / 8 <
      (3 ^ (n - 1) : ℝ) / 8) :
    (linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪ linearBadSet H 2).card <
      (traceOneSet n).card := by
  refine card_linearBadUnion_lt_of_sum_bounds hk hn H h0 h1 h2
    (max ‖(gaussSum (n := n)) / 3 * (psi 1 - psi 2)‖
      (max ‖-((1 + quadTwistSum (n := n) 1 1) / 3)‖
        ‖∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))‖)) ?_ ?_ ?_ ?_ hmax
  · exact le_max_left _ _
  · rw [traceFiber_chi_eq_gauss hk hn]
    exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- 候选高次端中，三个一次因子坏集的并严格小于全体时，
存在无底域根的高次端。 -/
theorem exists_no_linear_root_of_union_lt {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (H : (ZMod 3)[X])
    (hunion : (linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪
        linearBadSet H 2).card < (traceOneSet n).card) :
    ∃ β ∈ traceOneSet n,
      ∀ a : ZMod 3, ¬(X - C a ∣ H ^ 3 - minpoly (ZMod 3) β) := by
  classical
  have hsub : (linearBadSet (n := n) H 0 ∪ linearBadSet H 1 ∪ linearBadSet H 2) ⊆
      traceOneSet n := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · intro β hβ; exact (Finset.mem_filter.mp hβ).1
    · intro β hβ; exact (Finset.mem_filter.mp hβ).1
    · intro β hβ; exact (Finset.mem_filter.mp hβ).1
  obtain ⟨β, hβ, hnot⟩ :=
    Finset.not_subset.mp (fun hs => lt_irrefl _
      (hunion.trans_le (Finset.card_le_card hs)))
  refine ⟨β, hβ, fun a ha => hnot ?_⟩
  have key : ∀ a : ZMod 3, X - C a ∣ H ^ 3 - minpoly (ZMod 3) β →
      β ∈ linearBadSet (n := n) H a := fun a h => Finset.mem_filter.mpr ⟨hβ, h⟩
  rcases zmod3_eq_zero_one_two a with rfl | rfl | rfl
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (key 0 ha))))
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (key 1 ha))))
  · exact Finset.mem_union.mpr (Or.inr (key 2 ha))

/-! ## $D$-纤维上的迹常定性与 $W$ 的三倍像集公式

$D\beta=\beta^3-\beta$ 的纤维是底域陪集 $\beta_0+\mathbb F_3$。当 $3\mid n$ 时
底域元素的绝对迹为零，故同一条纤维上的元素迹相同。于是在迹 $1$ 集上，
每个非空纤维整体贡献三份，$W$ 化为像集上的三倍和。 -/

/-- 三次 Frobenius 的不动点恰为底域元素。 -/
theorem pow_three_eq_self_iff_mem_base {n : ℕ} [NeZero n] (β : L3 n) :
    β ^ 3 = β ↔ β ∈ Set.range (algebraMap (ZMod 3) (L3 n)) := by
  constructor
  · intro h
    have hprod : β * (β - 1) * (β - 2) = 0 := by
      rw [beta_mul_three_eq, h, sub_self]
    rcases mul_eq_zero.mp hprod with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, by rw [h0, map_zero]⟩
      · exact ⟨1, by rw [sub_eq_zero.mp h1, map_one]⟩
    · have hβ : β = 2 := sub_eq_zero.mp h2
      refine ⟨2, ?_⟩
      rw [hβ]
      exact map_ofNat (algebraMap (ZMod 3) (L3 n)) 2
  · rintro ⟨a, rfl⟩
    rw [← map_pow]
    have ha : a ^ 3 = a := by
      revert a
      decide
    rw [ha]

/-- $D\beta=0$ 当且仅当 $\beta$ 是底域元素。 -/
theorem frobDiff_eq_zero_iff {n : ℕ} [NeZero n] (β : L3 n) :
    frobDiff β = 0 ↔ β ∈ Set.range (algebraMap (ZMod 3) (L3 n)) := by
  rw [frobDiff, sub_eq_zero]
  exact pow_three_eq_self_iff_mem_base β

/-- $D(x-y)=Dx-Dy$（特征三）。 -/
theorem frobDiff_sub {n : ℕ} [NeZero n] (x y : L3 n) :
    frobDiff (x - y) = frobDiff x - frobDiff y := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  unfold frobDiff
  rw [sub_pow_char]
  ring

/-- $D(x+y)=Dx+Dy$（特征三）。 -/
theorem frobDiff_add {n : ℕ} [NeZero n] (x y : L3 n) :
    frobDiff (x + y) = frobDiff x + frobDiff y := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  unfold frobDiff
  rw [add_pow_char x y 3]
  ring

/-- 同一个 $D$-像差在底域中。 -/
theorem frobDiff_eq_iff_sub_mem_base {n : ℕ} [NeZero n] (β₁ β₂ : L3 n) :
    frobDiff β₁ = frobDiff β₂ ↔
      β₁ - β₂ ∈ Set.range (algebraMap (ZMod 3) (L3 n)) := by
  rw [← frobDiff_eq_zero_iff (β₁ - β₂), frobDiff_sub, sub_eq_zero]

/-- $3\mid n$ 时同一条 $D$-纤维上的迹相同。 -/
theorem trace_eq_of_frobDiff_eq {n : ℕ} [NeZero n] (h3 : 3 ∣ n)
    {β₁ β₂ : L3 n} (h : frobDiff β₁ = frobDiff β₂) :
    Algebra.trace (ZMod 3) (L3 n) β₁ = Algebra.trace (ZMod 3) (L3 n) β₂ := by
  obtain ⟨a, ha⟩ := (frobDiff_eq_iff_sub_mem_base β₁ β₂).mp h
  have hsub : Algebra.trace (ZMod 3) (L3 n) (β₁ - β₂) = 0 := by
    rw [← ha]
    exact trace_algebraMap_eq_zero_of_three_dvd h3 a
  rw [map_sub] at hsub
  exact sub_eq_zero.mp hsub

/-- 迹 $1$ 的归属在同一条 $D$-纤维上不变。 -/
theorem traceOne_iff_of_frobDiff_eq {n : ℕ} [NeZero n] (h3 : 3 ∣ n)
    {β₁ β₂ : L3 n} (h : frobDiff β₁ = frobDiff β₂) :
    β₁ ∈ traceOneSet n ↔ β₂ ∈ traceOneSet n := by
  rw [mem_traceOneSet, mem_traceOneSet, trace_eq_of_frobDiff_eq h3 h]

/-- 迹 $1$ 集中 $D\beta=x$ 的纤维：非空时恰有 $3$ 个元素。 -/
theorem card_fiber_traceOne {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (h3 : 3 ∣ n) {x : L3 n}
    (hne : ∃ β₀ ∈ traceOneSet n, frobDiff β₀ = x) :
    ((traceOneSet n).filter (fun β => frobDiff β = x)).card = 3 := by
  classical
  obtain ⟨β₀, hβ₀, hx⟩ := hne
  set e : ZMod 3 → L3 n := fun a => β₀ + algebraMap (ZMod 3) (L3 n) a with he
  have hinj : Function.Injective e := by
    intro a b hab
    have h : algebraMap (ZMod 3) (L3 n) a = algebraMap (ZMod 3) (L3 n) b := by
      simpa [he] using add_left_cancel hab
    exact (algebraMap (ZMod 3) (L3 n)).injective h
  have himage : ∀ a : ZMod 3,
      e a ∈ (traceOneSet n).filter (fun β => frobDiff β = x) := by
    intro a
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_traceOneSet, he]
      show Algebra.trace (ZMod 3) (L3 n)
        (β₀ + algebraMap (ZMod 3) (L3 n) a) = 1
      rw [map_add, trace_algebraMap_eq_zero_of_three_dvd h3 a, add_zero]
      exact mem_traceOneSet β₀ |>.mp hβ₀
    · show frobDiff (β₀ + algebraMap (ZMod 3) (L3 n) a) = x
      have hzero : frobDiff (algebraMap (ZMod 3) (L3 n) a) = 0 :=
        (frobDiff_eq_zero_iff _).mpr ⟨a, rfl⟩
      rw [frobDiff_add, hzero, add_zero]
      exact hx
  have hsucc : (Finset.univ.image e) =
      (traceOneSet n).filter (fun β => frobDiff β = x) := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact himage a
    · intro β hβ
      obtain ⟨-, hβx⟩ := Finset.mem_filter.mp hβ
      have hmem : β - β₀ ∈ Set.range (algebraMap (ZMod 3) (L3 n)) := by
        rw [← frobDiff_eq_iff_sub_mem_base]
        rw [hβx, hx]
      obtain ⟨a, ha⟩ := hmem
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      rw [he]
      show β₀ + algebraMap (ZMod 3) (L3 n) a = β
      rw [ha]
      ring
  rw [← hsucc, Finset.card_image_of_injective _ hinj]
  simp

/-- **$W$ 的三倍像集公式**：迹 $1$ 集上的每条非空 $D$-纤维贡献三份，
故 $W=3\sum_{x\in D(\text{迹}1)}\tilde\chi(x)$。 -/
theorem sum_traceOne_chiTilde_frobDiff_eq_three_mul_image
    {n : ℕ} [NeZero n] [Fintype (L3 n)] (h3 : 3 ∣ n) :
    (∑ β ∈ traceOneSet n, chiTilde (frobDiff β)) =
      (3 : ℂ) * ∑ x ∈ (traceOneSet n).image (frobDiff), chiTilde x := by
  classical
  have hmaps : ∀ β ∈ traceOneSet n,
      frobDiff β ∈ (traceOneSet n).image (frobDiff) :=
    fun β hβ => Finset.mem_image_of_mem _ hβ
  have hstep : ∀ x ∈ (traceOneSet n).image (frobDiff),
      (∑ β ∈ (traceOneSet n).filter (fun β => frobDiff β = x),
          chiTilde (frobDiff β)) = (3 : ℂ) * chiTilde x := by
    intro x hx
    obtain ⟨β₀, hβ₀, rfl⟩ := Finset.mem_image.mp hx
    have hconst : ∀ β ∈ (traceOneSet n).filter
        (fun β => frobDiff β = frobDiff β₀),
        chiTilde (frobDiff β) = chiTilde (frobDiff β₀) := by
      intro β hβ
      rw [(Finset.mem_filter.mp hβ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      card_fiber_traceOne h3 ⟨β₀, hβ₀, rfl⟩, nsmul_eq_mul]
    norm_num
  calc (∑ β ∈ traceOneSet n, chiTilde (frobDiff β))
      = ∑ x ∈ (traceOneSet n).image (frobDiff),
          ∑ β ∈ (traceOneSet n).filter (fun β => frobDiff β = x),
            chiTilde (frobDiff β) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    _ = ∑ x ∈ (traceOneSet n).image (frobDiff), (3 : ℂ) * chiTilde x :=
        Finset.sum_congr rfl hstep
    _ = (3 : ℂ) * ∑ x ∈ (traceOneSet n).image (frobDiff), chiTilde x := by
        rw [Finset.mul_sum]

/-- 原 $W=\sum_{\operatorname{Tr}\beta=1}\tilde\chi(\beta(\beta-1)(\beta-2))$
的三倍像集公式。 -/
theorem tripleSum_eq_three_mul_image {n : ℕ} [NeZero n] [Fintype (L3 n)]
    (h3 : 3 ∣ n) :
    (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) =
      (3 : ℂ) * ∑ x ∈ (traceOneSet n).image (frobDiff), chiTilde x := by
  rw [show (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) =
      ∑ β ∈ traceOneSet n, chiTilde (frobDiff β) from
    Finset.sum_congr rfl (fun β _ => by rw [beta_mul_three_eq, frobDiff])]
  exact sum_traceOne_chiTilde_frobDiff_eq_three_mul_image h3

end FormalDerivativeParity
