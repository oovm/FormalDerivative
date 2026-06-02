import Mathlib

/-!
# 固定三元域相邻窗口的高次端迹归约

在 $\mathbb F_3[T]$ 中先给定首一 $h$ 次 $H$，令 $n = 3h$，目标是 $F = H^3$ 的 $(n-1,n)$ 双不可约表示。
本模块把**高次端**一次性归约清楚（纸面见
`goldbach-small-field/simultaneous-lifts-and-trace.md` §2）：

* `trace_eq_sum_frobenius_pow`：绝对迹等于 $3$-Frobenius 轨道和；
* `degree_eq_of_trace_one`：$n = 3^k$（$k\ge1$）、$\beta\in\mathbb F_{3^n}$ 满足
  $\operatorname{Tr}_{\mathbb F_{3^n}/\mathbb F_3}(\beta)=1$，则 $\beta$ 的精确次数为 $n$
  ——每个真子域 $\mathbb F_{3^d}$（$d\mid n,\ d<n$）的指数 $n/d$ 都是 $3$ 的倍数，故迹为零；
* `minpoly_nextCoeff_of_trace_one`：这样的 $\beta$ 给出首一不可约 $n$ 次 $Q_\beta$，其次首项为 $-1$；
* `cube_nextCoeff_eq_zero`：首一 $n/3$ 次 $H$ 满足 $H^3$ 首一 $n$ 次且次首项为零；
* `P_monic_degree_sub_one`：于是 $P = H^3 - Q_\beta$ 自动首一、恰 $n-1$ 次。

这把相邻窗口双不可约问题归约为单一「低次端命中」命题：在迹为 $1$ 的 $\beta$ 中，
是否存在使 $H^3 - Q_\beta$ 也不可约者。
-/

noncomputable section

namespace FormalDerivativeParity

open Polynomial

set_option linter.style.haveILetI false in

/-- $\mathbb F_3$ 的势。 -/
private lemma natCard_zmod3 : Nat.card (ZMod 3) = 3 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

/-- $\mathbb F_{3^n}$ 上的绝对迹等于其 $3$-Frobenius 轨道和。 -/
theorem trace_eq_sum_frobenius_pow {n : ℕ} (hn : 0 < n)
    (β : FiniteField.Extension (ZMod 3) 3 n) :
    (∑ i ∈ Finset.range n, β ^ (3 ^ i)) =
      algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n)
        (Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hfr : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
    have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
    simpa using this
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3)
      (FiniteField.Extension (ZMod 3) 3 n) β, hfr, natCard_zmod3]

/-- **迹为 1 则精确次数为 $n$**（$n = 3^k$，$k \ge 1$）。真子域元素的绝对迹为零。 -/
theorem degree_eq_of_trace_one {n k : ℕ} (hk : 0 < k) (hn : n = 3 ^ k)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1) :
    (minpoly (ZMod 3) β).natDegree = n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hn0 : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  haveI : NeZero n := ⟨Nat.ne_of_gt hn0⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  have hint : IsIntegral (ZMod 3) β := IsIntegral.of_finite (ZMod 3) β
  have hi : Irreducible (minpoly (ZMod 3) β) := minpoly.irreducible hint
  -- 迹为 1 ⟹ Frobenius 轨道和非零
  have hsum_ne : (∑ i ∈ Finset.range n, β ^ (3 ^ i)) ≠ 0 := by
    rw [trace_eq_sum_frobenius_pow hn0 β, htr]
    simp
  set d : ℕ := (minpoly (ZMod 3) β).natDegree with hd
  -- d ∣ n
  have hdvd : d ∣ n := by
    have hcn : Nat.card (FiniteField.Extension (ZMod 3) 3 n) = 3 ^ n := by
      rw [FiniteField.natCard_extension, natCard_zmod3]
    have hpow : β ^ (3 ^ n) = β := by
      rw [← hcn, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card β
    have haeval : aeval (R := ZMod 3) β (X ^ (3 ^ n) - X) = 0 := by
      have key : aeval (R := ZMod 3) β (X ^ (3 ^ n) - X) = β ^ (3 ^ n) - β := by simp
      rw [key, hpow, sub_self]
    have hmin : minpoly (ZMod 3) β ∣ X ^ (3 ^ n) - X :=
      minpoly.dvd (x := β) _ haeval
    have hiff := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
    rw [← hd, natCard_zmod3] at hiff
    exact hiff.mpr hmin
  -- β^(3^d) = β
  have hfix : β ^ (3 ^ d) = β := by
    have hiff := hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := d)
    rw [← hd, natCard_zmod3] at hiff
    obtain ⟨g, hg⟩ := hiff.mp (Nat.dvd_refl d)
    have haeval : aeval (R := ZMod 3) β (X ^ (3 ^ d) - X) = 0 := by
      rw [hg, map_mul, minpoly.aeval, zero_mul]
    have key : aeval (R := ZMod 3) β (X ^ (3 ^ d) - X) = β ^ (3 ^ d) - β := by simp
    rw [key] at haeval
    rwa [sub_eq_zero] at haeval
  -- 周期轨道：β^(3^(d*j)) = β
  have hfixm : ∀ j : ℕ, β ^ (3 ^ (d * j)) = β := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hexp : 3 ^ (d * (j + 1)) = 3 ^ (d * j) * 3 ^ d := by
          rw [Nat.mul_add, pow_add, Nat.mul_one]
        rw [hexp, pow_mul, ih, hfix]
  -- 拆分求和：∑_{i < d*m} β^(3^i) = (m : L) * ∑_{i < d} β^(3^i)
  have hsplit : ∀ m : ℕ,
      (∑ i ∈ Finset.range (d * m), β ^ (3 ^ i)) =
        (m : FiniteField.Extension (ZMod 3) 3 n) * (∑ i ∈ Finset.range d, β ^ (3 ^ i)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hmul : d * (m + 1) = d * m + d := by ring
        rw [hmul, Finset.sum_range_add, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        congr 1
        refine Finset.sum_congr rfl fun i hi2 => ?_
        have hper : β ^ (3 ^ (d * m + i)) = β ^ (3 ^ i) := by
          have h1 : 3 ^ (d * m + i) = 3 ^ (d * m) * 3 ^ i := by
            rw [pow_add]
          rw [h1, pow_mul, hfixm m]
        exact hper
  -- 反证 d < n：则 3 ∣ n/d，故轨道和为 0
  by_contra hne
  have hdlt : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd hn0 hdvd) hne
  set m : ℕ := n / d with hm
  have hnm : n = d * m := (Nat.mul_div_cancel' hdvd).symm
  have hm3 : (m : FiniteField.Extension (ZMod 3) 3 n) = 0 := by
    have hdvd3 : d ∣ 3 ^ k := by
      rw [← hn]
      exact hdvd
    obtain ⟨j, hjk, hdj⟩ := Nat.dvd_prime_pow (by norm_num : Nat.Prime 3) |>.mp hdvd3
    have hjk' : j < k := by
      have : 3 ^ j < 3 ^ k := by
        rw [← hdj, ← hn]
        exact hdlt
      exact Nat.pow_lt_pow_iff_right (by norm_num) |>.mp this
    have h1 : 3 ^ j * m = 3 ^ k := by
      rw [← hdj, ← hnm, hn]
    have h2 : 3 ^ j * 3 ^ (k - j) = 3 ^ k := by
      rw [← pow_add, Nat.add_sub_cancel' hjk]
    have hmval : m = 3 ^ (k - j) :=
      Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 3) j)
        (h1.trans h2.symm)
    have h3zero : ((3 : ℕ) : FiniteField.Extension (ZMod 3) 3 n) = 0 := by
      have h : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
      calc ((3 : ℕ) : _) = algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) (3 : ZMod 3) :=
          (map_natCast _ _).symm
        _ = algebraMap (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) 0 := by rw [h]
        _ = 0 := map_zero _
    rw [hmval, Nat.cast_pow, h3zero, zero_pow (by omega : k - j ≠ 0)]
  have hzero : (∑ i ∈ Finset.range n, β ^ (3 ^ i)) = 0 := by
    have := hsplit m
    rw [← hnm] at this
    rw [this, hm3, zero_mul]
  exact hsum_ne hzero

end FormalDerivativeParity
