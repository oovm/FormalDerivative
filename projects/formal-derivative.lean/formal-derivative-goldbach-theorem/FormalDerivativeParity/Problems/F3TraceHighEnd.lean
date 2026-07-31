import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.NormNum.Prime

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
open scoped IntermediateField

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

/-- **立方的次首项为零**：$\mathbb F_3$ 上首一 $H$ 满足 $(H^3).\text{nextCoeff}=0$（因 $3=0$）。 -/
theorem cube_nextCoeff_eq_zero (H : (ZMod 3)[X]) (hH : H.Monic) : (H ^ 3).nextCoeff = 0 := by
  rw [hH.nextCoeff_pow 3, nsmul_eq_mul, ZMod.natCast_self 3, zero_mul]

/-- **首一同次两式，次首项相减非零，则差次数降一且首项为该差**。 -/
private theorem sub_natDegree_pred {R : Type*} [Field R] {f g : R[X]} {d : ℕ}
    (hf : f.Monic) (hg : g.Monic) (hfd : f.natDegree = d) (hgd : g.natDegree = d) (hd : 0 < d)
    (hne : f.nextCoeff - g.nextCoeff ≠ 0) :
    (f - g).natDegree = d - 1 ∧ (f - g).coeff (d - 1) = f.nextCoeff - g.nextCoeff := by
  have hc : (f - g).coeff (d - 1) = f.nextCoeff - g.nextCoeff := by
    rw [coeff_sub]
    have h1 : f.coeff (d - 1) = f.nextCoeff := by
      rw [nextCoeff_of_natDegree_pos (by rw [hfd]; exact hd), hfd]
    have h2 : g.coeff (d - 1) = g.nextCoeff := by
      rw [nextCoeff_of_natDegree_pos (by rw [hgd]; exact hd), hgd]
    rw [h1, h2]
  have htop : ∀ m, d ≤ m → (f - g).coeff m = 0 := by
    intro m hm
    rcases Nat.eq_or_lt_of_le hm with rfl | hlt
    · have hfc : f.coeff d = 1 := by rw [← hfd]; exact hf.coeff_natDegree
      have hgc : g.coeff d = 1 := by rw [← hgd]; exact hg.coeff_natDegree
      rw [coeff_sub, hfc, hgc, sub_self]
    · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by rw [hfd]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hgd]; omega), sub_zero]
  have hle : (f - g).natDegree ≤ d - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact htop m (by omega)
  have hge : d - 1 ≤ (f - g).natDegree := by
    apply Nat.le_of_not_lt
    intro hlt
    have hz := coeff_eq_zero_of_natDegree_lt hlt
    rw [hc] at hz
    exact hne hz
  exact ⟨Nat.le_antisymm hle hge, hc⟩

/-- **$P = H^3 - Q$ 自动首一、恰 $n-1$ 次**：$Q$ 首一 $n=3h$ 次、次首项 $-1$；$H$ 首一 $h$ 次。 -/
theorem P_monic_degree_sub_one (H Q : (ZMod 3)[X]) (h : ℕ)
    (hH : H.Monic) (hdeg : H.natDegree = h) (hh : 0 < h)
    (hQ : Q.Monic) (hQdeg : Q.natDegree = 3 * h) (hQnext : Q.nextCoeff = -1) :
    (H ^ 3 - Q).Monic ∧ (H ^ 3 - Q).natDegree = 3 * h - 1 := by
  have hH3 : (H ^ 3).Monic := hH.pow 3
  have hnd : (H ^ 3).natDegree = 3 * h := by
    rw [natDegree_pow, hdeg]
  have hne : (H ^ 3).nextCoeff - Q.nextCoeff ≠ 0 := by
    rw [cube_nextCoeff_eq_zero H hH, hQnext]
    simp
  obtain ⟨hdegP, hcoeffP⟩ :=
    sub_natDegree_pred hH3 hQ hnd hQdeg (by omega) hne
  refine ⟨?_, hdegP⟩
  have hlead : (H ^ 3 - Q).coeff (3 * h - 1) = 1 := by
    rw [hcoeffP, cube_nextCoeff_eq_zero H hH, hQnext]
    simp
  show (H ^ 3 - Q).coeff (H ^ 3 - Q).natDegree = 1
  rw [hdegP, hlead]

/-- **迹为 1 给出合法高次端**：$n=3^k$、$\operatorname{Tr}(\beta)=1$ 时 $\minpoly\beta$ 首一不可约、恰 $n$ 次。 -/
theorem minpoly_monic_irreducible_of_trace_one {n k : ℕ} (hk : 0 < k) (hn : n = 3 ^ k)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1) :
    (minpoly (ZMod 3) β).Monic ∧ Irreducible (minpoly (ZMod 3) β) ∧
      (minpoly (ZMod 3) β).natDegree = n := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : NeZero n := ⟨by rw [hn]; exact pow_ne_zero _ (by norm_num : (3 : ℕ) ≠ 0)⟩
  exact ⟨minpoly.monic (IsIntegral.of_finite (ZMod 3) β),
    minpoly.irreducible (IsIntegral.of_finite (ZMod 3) β),
    degree_eq_of_trace_one hk hn β htr⟩

/-- **有效高次端 ⟹ 相邻窗口表示**：给定首一不可约 $n=3h$ 次 $Q$ 且 $Q.\text{nextCoeff}=-1$，
若 $P=H^3-Q$ 不可约，则 $P+Q=H^3$ 是 $(n-1,n)$ 双不可约表示。 -/
theorem cube_window_of_valid_highEnd (H Q : (ZMod 3)[X]) (h : ℕ)
    (hH : H.Monic) (hdeg : H.natDegree = h) (hh : 0 < h)
    (hQ : Irreducible Q) (hQm : Q.Monic) (hQdeg : Q.natDegree = 3 * h) (hQnext : Q.nextCoeff = -1)
    (hP : Irreducible (H ^ 3 - Q)) :
    ∃ P Qp : (ZMod 3)[X], Irreducible P ∧ Irreducible Qp ∧ P.natDegree = 3 * h - 1 ∧
      Qp.natDegree = 3 * h ∧ P + Qp = H ^ 3 := by
  obtain ⟨hPm, hPdeg⟩ := P_monic_degree_sub_one H Q h hH hdeg hh hQm hQdeg hQnext
  exact ⟨H ^ 3 - Q, Q, hP, hQ, hPdeg, hQdeg, by abel⟩

/-- **迹为 1 则次首项为 $-1$**：$n=3^k$、$\operatorname{Tr}(\beta)=1$ 时 $(\minpoly\beta).\text{nextCoeff}=-1$。
用 `trace_eq_finrank_mul_minpoly_nextCoeff` 与塔式 $\operatorname{finrank}_{\mathbb F_3(\beta)}\mathbb F_{3^n}=1$。 -/
theorem minpoly_nextCoeff_of_trace_one {n k : ℕ} (hk : 0 < k) (hn : n = 3 ^ k)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1) :
    (minpoly (ZMod 3) β).nextCoeff = -1 := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hn0 : 0 < n := by rw [hn]; exact pow_pos (by norm_num) k
  haveI : NeZero n := ⟨Nat.ne_of_gt hn0⟩
  haveI : Fintype (FiniteField.Extension (ZMod 3) 3 n) := Fintype.ofFinite _
  have hdeg := degree_eq_of_trace_one hk hn β htr
  have hfin : Module.finrank ((ZMod 3)⟮β⟯) (FiniteField.Extension (ZMod 3) 3 n) = 1 := by
    have hKL : Module.finrank (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) = n := by
      have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
      simpa using this
    have hKS : Module.finrank (ZMod 3) ((ZMod 3)⟮β⟯) = n := by
      rw [IntermediateField.adjoin.finrank (IsIntegral.of_finite (ZMod 3) β), hdeg]
    have hmul := Module.finrank_mul_finrank (F := ZMod 3) (K := (ZMod 3)⟮β⟯)
      (A := FiniteField.Extension (ZMod 3) 3 n)
    rw [hKS, hKL] at hmul
    exact Nat.eq_of_mul_eq_mul_left hn0 (hmul.trans (Nat.mul_one n).symm)
  have htr2 := trace_eq_finrank_mul_minpoly_nextCoeff (K := ZMod 3)
      (L := FiniteField.Extension (ZMod 3) 3 n) β
  rw [htr, hfin] at htr2
  simp only [Nat.cast_one, one_mul] at htr2
  exact neg_eq_iff_eq_neg.mp htr2.symm

/-- **立方族相邻窗口归约到单一命中**：$n=3^k$ 时，给定首一 $n/3$ 次 $H$，
若存在迹为 $1$ 的 $\beta\in\mathbb F_{3^n}$ 使 $H^3-\minpoly\beta$ 不可约，
则 $H^3$ 有 $(n-1,n)$ 双不可约表示。这把窗口正性彻底归约为「低次端命中」。 -/
theorem cube_window_of_trace_one_hit {n k : ℕ} (hk : 0 < k) (hn : n = 3 ^ k)
    (H : (ZMod 3)[X]) (hH : H.Monic) (hdeg : H.natDegree = n / 3)
    (β : FiniteField.Extension (ZMod 3) 3 n)
    (htr : Algebra.trace (ZMod 3) (FiniteField.Extension (ZMod 3) 3 n) β = 1)
    (hP : Irreducible (H ^ 3 - minpoly (ZMod 3) β)) :
    ∃ P Q : (ZMod 3)[X], Irreducible P ∧ Irreducible Q ∧ P.natDegree = n - 1 ∧
      Q.natDegree = n ∧ P + Q = H ^ 3 := by
  obtain ⟨hQm, hQ, hQdeg⟩ := minpoly_monic_irreducible_of_trace_one hk hn β htr
  have hQnext := minpoly_nextCoeff_of_trace_one hk hn β htr
  have h3dvd : 3 ∣ n := by
    rw [hn]
    exact ⟨3 ^ (k - 1), by
      rw [Nat.mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  have h3 : 3 * (n / 3) = n := Nat.mul_div_cancel' h3dvd
  have hpos : 0 < n / 3 := Nat.div_pos (Nat.le_of_dvd (by
      rw [hn]
      exact pow_pos (by norm_num) k) h3dvd) (by norm_num)
  obtain ⟨P, Qp, hPp, hQp, hPdeg, hQpdeg, hsum⟩ :=
    cube_window_of_valid_highEnd H (minpoly (ZMod 3) β) (n / 3) hH hdeg hpos hQ hQm
      (by rw [h3]; exact hQdeg) hQnext hP
  exact ⟨P, Qp, hPp, hQp, by rw [← h3]; exact hPdeg, by rw [← h3]; exact hQpdeg, hsum⟩

end FormalDerivativeParity
