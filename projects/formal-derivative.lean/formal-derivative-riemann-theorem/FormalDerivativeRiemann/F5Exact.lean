import FormalDerivativeRiemann.EulerCounting
import FormalDerivativeRiemann.StepanovBaseline
import FormalDerivativeRiemann.FixedRatioBound
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.FieldTheory.Perfect

set_option maxHeartbeats 2000000
set_option autoImplicit false

/-!
# Euler 桥第三层：从实际点集到精确公式

`EulerCounting` 给出 `B_j` 的双计数与二阶递推。本文件把**实际仿射点数**接到 `B_j`：

* `etaK`：有限域上的二次特征；`etaK_eq_eta5Z_norm` 把它写成基域范数的 `eta5Z`。
* `norm_algebraMap_sub` / `norm_sub_algebraMap` / `norm_M2P_eval`：用幂基
  `norm_powerBasis_sub` 与塔式范数公式，算出 `N_{K/k}(M(x))`。
* `etaK_M2P_eval`：**逐元素等式** `η_{5^j}(M(x)) = χ(P)^{j/deg P}`，
  `P = minpoly x`；重数 `j/deg P` 来自塔式次数公式，不依赖 Frobenius 轨道计数。
* `card_minpoly_fiber`：每个 `d` 次首一不可约 `P`（`d | j`）恰有 `d` 个根；
  用 `Polynomial.card_rootSet_eq_natDegree` 与 `FiniteField.isSquare_iff` 计数。
* `sum_etaK_M2P_eq_B5`：**按极小多项式分组** `Σ_x η(M(x)) = B_j`。
* `E5_eq_BZ5`：`E_j = N_aff(5^j) - 5^j = B_j`，经 `GaloisField 5 j` 实例化。
* `E5_recurrence`、`E5_exact`、`E5_sq_bound`：递推、精确公式
  `N_aff(5^j) = 5^j - ((-1+2i)^j + (-1-2i)^j)` 与双侧平方根界
  `E_j² ≤ 4·5^j`。
-/

namespace FormalDerivativeRiemann

open Finset Polynomial IntermediateField

/-! ## 有限域上的二次特征 -/

/-- 有限域 `K` 上的二次特征，取整数值。 -/
noncomputable def etaK (K : Type*) [Field K] [Fintype K] (z : K) : ℤ := by
  classical
  exact if z = 0 then 0 else if z ^ ((Fintype.card K - 1) / 2) = 1 then 1 else -1

theorem eta5Z_cast (a : ZMod 5) : ((eta5Z a : ℤ) : ZMod 5) = a ^ 2 := by
  revert a
  decide

theorem eta5Z_eq_one_of_sq {a : ZMod 5} (h : a ^ 2 = 1) : eta5Z a = 1 := by
  revert h
  revert a
  decide

theorem eta5Z_eq_neg_one_of_sq {a : ZMod 5} (h : a ^ 2 = -1) : eta5Z a = -1 := by
  revert h
  revert a
  decide

theorem four_dvd_five_pow_sub_one (j : ℕ) : 4 ∣ 5 ^ j - 1 := by
  induction j with
  | zero => norm_num
  | succ k ih =>
      have hk : 1 ≤ 5 ^ k := Nat.one_le_pow k 5 (by norm_num)
      have h : 5 ^ (k + 1) - 1 = 5 * (5 ^ k - 1) + 4 := by
        rw [pow_succ]
        omega
      rw [h]
      exact dvd_add (dvd_mul_of_dvd_right ih 5) (by norm_num)

variable {K : Type*} [Field K] [Fintype K] [Algebra (ZMod 5) K]

theorem etaK_eq_eta5Z_norm (j : ℕ) (hj : 1 ≤ j) (hcard : Fintype.card K = 5 ^ j) (z : K) :
    etaK K z = eta5Z (Algebra.norm (ZMod 5) z) := by
  classical
  by_cases hz : z = 0
  · subst hz
    rw [etaK, if_pos rfl, Algebra.norm_zero]
    simp [eta5Z]
  · have h4 := four_dvd_five_pow_sub_one j
    have h2dvd : 2 ∣ Fintype.card K - 1 := by
      rw [hcard]
      exact dvd_trans (by norm_num : 2 ∣ 4) h4
    have hexp : 2 * ((Fintype.card K - 1) / 4) = (Fintype.card K - 1) / 2 := by
      rw [hcard]
      obtain ⟨c, hc⟩ := h4
      rw [hc]
      omega
    have hnorm : algebraMap (ZMod 5) K (Algebra.norm (ZMod 5) z) =
        z ^ ((Fintype.card K - 1) / 4) := by
      have h := FiniteField.algebraMap_norm_eq_pow (K := ZMod 5) (K' := K) (x := z)
      rw [Nat.card_eq_fintype_card, Nat.card_zmod, hcard] at h
      simpa [hcard] using h
    have hexp' : (Fintype.card K - 1) / 4 * 2 = (Fintype.card K - 1) / 2 := by omega
    have hsq : algebraMap (ZMod 5) K ((Algebra.norm (ZMod 5) z) ^ 2) =
        z ^ ((Fintype.card K - 1) / 2) := by
      rw [map_pow, hnorm, ← pow_mul, hexp']
    have hspow : (z ^ ((Fintype.card K - 1) / 2)) ^ 2 = 1 := by
      have h2s : 2 * ((Fintype.card K - 1) / 2) = Fintype.card K - 1 :=
        Nat.mul_div_cancel' h2dvd
      rw [sq, ← pow_add, show (Fintype.card K - 1) / 2 + (Fintype.card K - 1) / 2 =
        2 * ((Fintype.card K - 1) / 2) from by ring, h2s]
      exact FiniteField.pow_card_sub_one_eq_one z hz
    by_cases h1 : z ^ ((Fintype.card K - 1) / 2) = 1
    · rw [etaK, if_neg hz, if_pos h1]
      refine (eta5Z_eq_one_of_sq ?_).symm
      apply (algebraMap (ZMod 5) K).injective
      rw [hsq, h1, map_one]
    · have hneg : z ^ ((Fintype.card K - 1) / 2) = -1 := by
        rcases sq_eq_one_iff.mp hspow with h | h
        · exact absurd h h1
        · exact h
      rw [etaK, if_neg hz, if_neg h1]
      refine (eta5Z_eq_neg_one_of_sq ?_).symm
      apply (algebraMap (ZMod 5) K).injective
      rw [hsq, hneg, map_neg, map_one]

theorem etaK_mul (j : ℕ) (hj : 1 ≤ j) (hcard : Fintype.card K = 5 ^ j) (a b : K) :
    etaK K (a * b) = etaK K a * etaK K b := by
  rw [etaK_eq_eta5Z_norm j hj hcard, etaK_eq_eta5Z_norm j hj hcard,
    etaK_eq_eta5Z_norm j hj hcard, map_mul, eta5Z_mul]

/-! ## 范数与极小多项式 -/

theorem eta5Z_neg_one_pow (n : ℕ) : eta5Z ((-1 : ZMod 5) ^ n) = 1 := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]
    decide
  · rw [h.neg_one_pow]
    decide

theorem eta5Z_pow (a : ZMod 5) (m : ℕ) : eta5Z (a ^ m) = eta5Z a ^ m := by
  induction m with
  | zero => simp [eta5Z]
  | succ k ih => rw [pow_succ, eta5Z_mul, ih, pow_succ]

theorem finrank_eq_of_card {j : ℕ} (hcard : Fintype.card K = 5 ^ j) :
    Module.finrank (ZMod 5) K = j := by
  have h := FiniteField.pow_finrank_eq_card 5 K
  rw [hcard] at h
  exact Nat.pow_right_injective (by norm_num) h

/-- 幂基上的范数恒等式。 -/
theorem norm_powerBasis_sub {k L : Type*} [Field k] [Field L] [Algebra k L]
    (b : PowerBasis k L) (t : k) :
    Algebra.norm k (algebraMap k L t - b.gen) = (minpoly k b.gen).eval t := by
  classical
  rw [Algebra.norm_eq_matrix_det b.basis, ← charpoly_leftMulMatrix b,
    Matrix.eval_charpoly, map_sub, AlgHom.commutes]
  simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply]
  rfl

/-- `t - x` 的范数等于极小多项式在 `t` 的取值 `m` 次幂。 -/
theorem norm_algebraMap_sub (j : ℕ) (hcard : Fintype.card K = 5 ^ j) (x : K) (t : ZMod 5) :
    Algebra.norm (ZMod 5) (algebraMap (ZMod 5) K t - x)
      = (minpoly (ZMod 5) x).eval t ^ (j / (minpoly (ZMod 5) x).natDegree) := by
  have hx : IsIntegral (ZMod 5) x := Algebra.IsIntegral.isIntegral x
  have hfj : Module.finrank (ZMod 5) K = j := finrank_eq_of_card hcard
  have hdl : Module.finrank (ZMod 5) ((ZMod 5)⟮x⟯) = (minpoly (ZMod 5) x).natDegree :=
    IntermediateField.adjoin.finrank hx
  have htower : Module.finrank (ZMod 5) ((ZMod 5)⟮x⟯) * Module.finrank ((ZMod 5)⟮x⟯) K
      = Module.finrank (ZMod 5) K :=
    Module.finrank_mul_finrank (ZMod 5) ((ZMod 5)⟮x⟯) K
  have hm : Module.finrank ((ZMod 5)⟮x⟯) K = j / (minpoly (ZMod 5) x).natDegree := by
    have hdpos : (minpoly (ZMod 5) x).natDegree ≠ 0 :=
      (minpoly.natDegree_pos hx).ne'
    rw [hdl, hfj] at htower
    exact Nat.eq_div_of_mul_eq_right hdpos htower
  have hgen : algebraMap ((ZMod 5)⟮x⟯) K (IntermediateField.AdjoinSimple.gen (ZMod 5) x) = x :=
    IntermediateField.AdjoinSimple.algebraMap_gen (ZMod 5) x
  have hst : algebraMap (ZMod 5) K t
      = algebraMap ((ZMod 5)⟮x⟯) K (algebraMap (ZMod 5) ((ZMod 5)⟮x⟯) t) :=
    (IsScalarTower.algebraMap_apply (ZMod 5) ((ZMod 5)⟮x⟯) K t).symm
  have hfactor : algebraMap (ZMod 5) K t - x
      = algebraMap ((ZMod 5)⟮x⟯) K (algebraMap (ZMod 5) ((ZMod 5)⟮x⟯) t -
          IntermediateField.AdjoinSimple.gen (ZMod 5) x) := by
    rw [map_sub, hgen, ← hst]
  rw [hfactor, ← Algebra.norm_norm (R := ZMod 5) (S := (ZMod 5)⟮x⟯) (A := K),
    Algebra.norm_algebraMap, map_pow, hm]
  congr 1
  have h := norm_powerBasis_sub (IntermediateField.adjoin.powerBasis hx) t
  rw [IntermediateField.adjoin.powerBasis_gen] at h
  rw [h, IntermediateField.minpoly_gen]

/-- `x - t` 的范数：多出 `(-1)^j` 符号。 -/
theorem norm_sub_algebraMap (j : ℕ) (hcard : Fintype.card K = 5 ^ j) (x : K) (t : ZMod 5) :
    Algebra.norm (ZMod 5) (x - algebraMap (ZMod 5) K t)
      = (-1) ^ j * (minpoly (ZMod 5) x).eval t ^ (j / (minpoly (ZMod 5) x).natDegree) := by
  have hneg1 : Algebra.norm (ZMod 5) (-1 : K) = (-1) ^ Module.finrank (ZMod 5) K := by
    rw [show (-1 : K) = algebraMap (ZMod 5) K (-1) by simp, Algebra.norm_algebraMap]
  rw [show x - algebraMap (ZMod 5) K t = (-1 : K) * (algebraMap (ZMod 5) K t - x) by ring,
    map_mul, hneg1, norm_algebraMap_sub j hcard x t, finrank_eq_of_card hcard]

/-- `M(x)` 的范数。 -/
theorem norm_M2P_eval (j : ℕ) (hcard : Fintype.card K = 5 ^ j) (x : K) :
    Algebra.norm (ZMod 5) ((M2P : K[X]).eval x)
      = (-1) ^ j * ((minpoly (ZMod 5) x).eval 0 * (minpoly (ZMod 5) x).eval 1 *
          (minpoly (ZMod 5) x).eval 2) ^ (j / (minpoly (ZMod 5) x).natDegree) := by
  have hM : (M2P : K[X]).eval x = (x - algebraMap (ZMod 5) K 0) *
      (x - algebraMap (ZMod 5) K 1) * (x - algebraMap (ZMod 5) K 2) := by
    simp only [M2P, eval_mul, eval_sub, eval_X, eval_C, eval_one, eval_ofNat, map_zero, map_one,
      map_ofNat, sub_zero]
  rw [hM, map_mul, map_mul, norm_sub_algebraMap j hcard x 0,
    norm_sub_algebraMap j hcard x 1, norm_sub_algebraMap j hcard x 2]
  conv_rhs => rw [mul_pow, mul_pow]
  have h2 : ((-1 : ZMod 5) ^ j) ^ 2 = 1 := by
    rw [← pow_mul]
    exact Even.neg_one_pow ⟨j, by ring⟩
  have h3 : ((-1 : ZMod 5) ^ j) ^ 3 = (-1 : ZMod 5) ^ j := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, h2, one_mul]
  calc ((-1 : ZMod 5) ^ j * (minpoly (ZMod 5) x).eval 0 ^
        (j / (minpoly (ZMod 5) x).natDegree)) *
        ((-1 : ZMod 5) ^ j * (minpoly (ZMod 5) x).eval 1 ^
          (j / (minpoly (ZMod 5) x).natDegree)) *
        ((-1 : ZMod 5) ^ j * (minpoly (ZMod 5) x).eval 2 ^
          (j / (minpoly (ZMod 5) x).natDegree))
      = ((-1 : ZMod 5) ^ j) ^ 3 *
          ((minpoly (ZMod 5) x).eval 0 ^ (j / (minpoly (ZMod 5) x).natDegree) *
            (minpoly (ZMod 5) x).eval 1 ^ (j / (minpoly (ZMod 5) x).natDegree) *
            (minpoly (ZMod 5) x).eval 2 ^ (j / (minpoly (ZMod 5) x).natDegree)) := by
        ring
    _ = (-1 : ZMod 5) ^ j *
          ((minpoly (ZMod 5) x).eval 0 ^ (j / (minpoly (ZMod 5) x).natDegree) *
            (minpoly (ZMod 5) x).eval 1 ^ (j / (minpoly (ZMod 5) x).natDegree) *
            (minpoly (ZMod 5) x).eval 2 ^ (j / (minpoly (ZMod 5) x).natDegree)) := by
        rw [h3]

/-- 逐元素的特征等式。 -/
theorem etaK_M2P_eval (j : ℕ) (hj : 1 ≤ j) (hcard : Fintype.card K = 5 ^ j) (x : K) :
    etaK K ((M2P : K[X]).eval x)
      = chi5Z (minpoly (ZMod 5) x) ^ (j / (minpoly (ZMod 5) x).natDegree) := by
  rw [etaK_eq_eta5Z_norm j hj hcard, norm_M2P_eval j hcard x, eta5Z_mul,
    eta5Z_neg_one_pow, one_mul, eta5Z_pow]
  congr 1
  unfold chi5Z
  rw [eta5Z_mul, eta5Z_mul]

/-! ## 极小多项式纤维计数 -/

theorem minpoly_natDegree_dvd (j : ℕ) (hcard : Fintype.card K = 5 ^ j) (x : K) :
    (minpoly (ZMod 5) x).natDegree ∣ j := by
  have hx : IsIntegral (ZMod 5) x := Algebra.IsIntegral.isIntegral x
  refine (minpoly.irreducible hx).natDegree_dvd_of_dvd_X_pow_card_pow_sub_X ?_
  rw [Nat.card_zmod, minpoly.dvd_iff, map_sub, map_pow, aeval_X, ← hcard]
  rw [FiniteField.pow_card, sub_self]

theorem card_minpoly_fiber (j : ℕ) (hcard : Fintype.card K = 5 ^ j) {P : (ZMod 5)[X]}
    (hP : P.Monic) (hPi : Irreducible P) :
    (Finset.univ.filter (fun x : K => minpoly (ZMod 5) x = P)).card
      = if P.natDegree ∣ j then P.natDegree else 0 := by
  classical
  by_cases hdj : P.natDegree ∣ j
  · rw [if_pos hdj]
    have hsep : P.Separable := PerfectField.separable_of_irreducible hPi
    have hdvd : P ∣ (X : (ZMod 5)[X]) ^ Fintype.card K - X := by
      rw [hcard]
      simpa [Nat.card_zmod] using hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hdj
    have hsplit : (P.map (algebraMap (ZMod 5) K)).Splits := by
      refine (FiniteField.splits_X_pow_card_sub_X 5 (K := K)).of_dvd ?_ ?_
      · simpa using Polynomial.X_pow_sub_X_ne_zero (R := K) Fintype.one_lt_card
      · have := map_dvd (algebraMap (ZMod 5) K) hdvd
        simpa using this
    have hset : (Finset.univ.filter (fun x : K => minpoly (ZMod 5) x = P))
        = (P.rootSet K).toFinset := by
      ext x
      rw [Finset.mem_filter, Set.mem_toFinset, Polynomial.mem_rootSet]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro h
        exact ⟨hP.ne_zero, by
          rw [← minpoly.eq_iff_aeval_eq_zero hPi hP]
          exact h.symm⟩
      · rintro ⟨-, haeval⟩
        exact ((minpoly.eq_iff_aeval_eq_zero hPi hP).mpr haeval).symm
    rw [hset, Set.toFinset_card]
    exact card_rootSet_eq_natDegree hsep hsplit
  · rw [if_neg hdj]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem ?_)
    intro x hx
    rw [Finset.mem_filter] at hx
    have h := minpoly_natDegree_dvd j hcard x
    rw [hx.2] at h
    exact hdj h

/-! ## 按极小多项式分组 -/

theorem sum_irrMonicFinsetLE_B5 (j : ℕ) (hj : 1 ≤ j) :
    (∑ P ∈ irrMonicFinsetLE j,
        (if P.natDegree ∣ j then (P.natDegree : ℂ) * chi5M P ^ (j / P.natDegree) else 0))
      = B5 j := by
  classical
  have hdisj : (↑(Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
      (fun d => irrMonicFinset d) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr (fun P hPa hPb => by
      rw [mem_irrMonicFinset] at hPa hPb
      exact hab (hPa.2.2.symm.trans hPb.2.2))
  rw [irrMonicFinsetLE, Finset.sum_biUnion hdisj, B5]
  have hinner : ∀ d ∈ Finset.range (j + 1),
      (∑ P ∈ irrMonicFinset d,
          (if P.natDegree ∣ j then (P.natDegree : ℂ) * chi5M P ^ (j / P.natDegree) else 0))
        = (if d ∣ j then (d : ℂ) * ∑ P ∈ irrMonicFinset d, chi5M P ^ (j / d) else 0) := by
    intro d _
    by_cases hdj : d ∣ j
    · rw [if_pos hdj, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro P hP
      rw [mem_irrMonicFinset] at hP
      rw [hP.2.2, if_pos hdj]
    · rw [if_neg hdj]
      refine Finset.sum_eq_zero ?_
      intro P hP
      rw [mem_irrMonicFinset] at hP
      rw [hP.2.2, if_neg hdj]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  have hfilter : (Finset.range (j + 1)).filter (fun d => d ∣ j) = j.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨hdn, hdj⟩
      exact ⟨hdj, by omega⟩
    · rintro ⟨hdj, -⟩
      have hle : d ≤ j := Nat.le_of_dvd hj hdj
      exact ⟨by omega, hdj⟩
  rw [hfilter]

/-- **主分组恒等式**：`Σ_x η(M(x)) = B_j`。 -/
theorem sum_etaK_M2P_eq_B5 (j : ℕ) (hj : 1 ≤ j) (hcard : Fintype.card K = 5 ^ j) :
    ((∑ x : K, etaK K ((M2P : K[X]).eval x) : ℤ) : ℂ) = B5 j := by
  classical
  push_cast
  have hstep : ∀ x : K, (etaK K ((M2P : K[X]).eval x) : ℂ)
      = ∑ P ∈ irrMonicFinsetLE j,
          (if minpoly (ZMod 5) x = P then (chi5Z P : ℂ) ^ (j / P.natDegree) else 0) := by
    intro x
    have hx : IsIntegral (ZMod 5) x := Algebra.IsIntegral.isIntegral x
    have hmem : minpoly (ZMod 5) x ∈ irrMonicFinsetLE j := by
      rw [mem_irrMonicFinsetLE]
      exact ⟨minpoly.monic hx, minpoly.irreducible hx,
        Nat.le_of_dvd (by omega) (minpoly_natDegree_dvd j hcard x)⟩
    rw [etaK_M2P_eval j hj hcard x]
    push_cast
    rw [Finset.sum_eq_single (minpoly (ZMod 5) x)]
    · rw [if_pos rfl]
    · intro P _ hP
      rw [if_neg (fun h => hP h.symm)]
    · exact fun hnot => absurd hmem hnot
  rw [Finset.sum_congr rfl (fun x _ => hstep x), Finset.sum_comm]
  have hinner : ∀ P ∈ irrMonicFinsetLE j,
      (∑ x : K, (if minpoly (ZMod 5) x = P then (chi5Z P : ℂ) ^ (j / P.natDegree) else 0))
        = (if P.natDegree ∣ j then (P.natDegree : ℂ) * chi5M P ^ (j / P.natDegree) else 0) := by
    intro P hP
    obtain ⟨hPm, hPi, -⟩ := mem_irrMonicFinsetLE.mp hP
    have hcard' := card_minpoly_fiber j hcard hPm hPi
    rw [← Finset.sum_filter, Finset.sum_const, hcard', nsmul_eq_mul]
    by_cases hdj : P.natDegree ∣ j
    · rw [if_pos hdj, if_pos hdj]
      congr 1
      rw [chi5M_eq_chi5Z]
    · rw [if_neg hdj, if_neg hdj, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl hinner, sum_irrMonicFinsetLE_B5 j hj]

/-! ## 纤维基数与二次特征 -/

theorem fiberAll_card_eq_eta [DecidableEq K] (j : ℕ) (hj : 1 ≤ j)
    (hcard : Fintype.card K = 5 ^ j) (a : K) (hch : CharP K 5) :
    ((fiberAll (F := K) a).card : ℤ) = 1 + etaK K ((M2P : K[X]).eval a) := by
  classical
  haveI := hch
  set c := (M2P : K[X]).eval a with hc
  have h2 : (2 : K) ≠ 0 := by
    have h' : ((2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K 5 2]
      norm_num
    simpa using h'
  have hodd : Odd (Fintype.card K) := by
    rw [hcard]
    exact Odd.pow (a := (5 : ℕ)) (by norm_num)
  have h2s : 2 * (Fintype.card K / 2) = Fintype.card K - 1 :=
    Nat.two_mul_odd_div_two (Nat.odd_iff.mp hodd)
  have hexp : (Fintype.card K - 1) / 2 = Fintype.card K / 2 := by omega
  by_cases hM : c = 0
  · have hsingle : fiberAll (F := K) a = {0} := by
      apply Finset.ext
      intro b
      rw [fiberAll, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hb⟩
        have hb0 : b ^ 2 = 0 := by rw [hb]; exact hM
        have h' : b * b = 0 := by simpa [pow_two] using hb0
        exact mul_self_eq_zero.mp h'
      · rintro rfl
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hc, hM]
        simp
    rw [hsingle, Finset.card_singleton, etaK, if_pos hM]
    norm_num
  · by_cases hsq : ∃ b : K, b ^ 2 = c
    · obtain ⟨b, hb⟩ := hsq
      have hb0 : b ≠ 0 := by
        rintro rfl
        rw [zero_pow (by norm_num : 2 ≠ 0)] at hb
        exact hM hb.symm
      have hfib : fiberAll (F := K) a = {b, -b} := by
        apply Finset.ext
        intro y
        rw [fiberAll, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, hy⟩
          have hsq2 : y ^ 2 = b ^ 2 := by rw [hy, hb]
          rcases (sq_eq_sq_iff_eq_or_eq_neg y b).mp hsq2 with h | h
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_univ _, hb⟩
          · exact ⟨Finset.mem_univ _, by rw [neg_sq, hb]⟩
      have hbne : b ≠ -b := by
        intro h
        have h2b : (2 : K) * b = 0 := by linear_combination h
        exact (mul_ne_zero h2 hb0) h2b
      rw [hfib, Finset.card_insert_of_notMem (by simpa using hbne), Finset.card_singleton]
      have heta : etaK K c = 1 := by
        rw [etaK, if_neg hM, if_pos]
        rw [hexp, ← hb, ← pow_mul, h2s]
        exact FiniteField.pow_card_sub_one_eq_one b hb0
      rw [heta]
      norm_num
    · have hempty : fiberAll (F := K) a = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro y hy
        rw [fiberAll, Finset.mem_filter] at hy
        exact hsq ⟨y, hy.2⟩
      have hne : c ^ ((Fintype.card K - 1) / 2) ≠ 1 := by
        intro h1
        apply hsq
        have hsq' : IsSquare c := by
          rw [FiniteField.isSquare_iff (by rw [ringChar.eq K 5]; norm_num) hM]
          rw [← hexp]
          exact h1
        obtain ⟨r, hr⟩ := hsq'
        exact ⟨r, by rw [pow_two]; exact hr.symm⟩
      rw [hempty, Finset.card_empty, etaK, if_neg hM, if_neg hne]
      norm_num

/-! ## `𝔽_{5^j}` 上的实际点数 -/

/-- `𝔽_{5^j}`。 -/
abbrev F5j (j : ℕ) := GaloisField 5 j

noncomputable instance (j : ℕ) : Fintype (F5j j) := Fintype.ofFinite _

/-- 仿射点数 `N_aff(5^j)`。 -/
noncomputable def Naff5 (j : ℕ) : ℕ := by
  classical
  exact Fintype.card (AffinePointP (F := F5j j))

/-- 点数误差 `E_j = N_aff(5^j) - 5^j`。 -/
noncomputable def E5 (j : ℕ) : ℤ := (Naff5 j : ℤ) - 5 ^ j

theorem card_F5j {j : ℕ} (hj : 1 ≤ j) : Fintype.card (F5j j) = 5 ^ j := by
  rw [Fintype.card_eq_nat_card]
  exact GaloisField.card 5 j (by omega)

theorem charP_F5j (j : ℕ) : CharP (F5j j) 5 := inferInstance

/-- 点数误差就是二次特征和。 -/
theorem E5_eq_sum_eta (j : ℕ) (hj : 1 ≤ j) :
    E5 j = ∑ x : F5j j, etaK (F5j j) ((M2P : (F5j j)[X]).eval x) := by
  classical
  have hcard := card_F5j hj
  have hch := charP_F5j j
  have hsum : Naff5 j = ∑ a : F5j j, (fiberAll (F := F5j j) a).card := by
    unfold Naff5
    exact affine_card_eq_sum_fiberAll
  have hfib : ∀ a : F5j j,
      ((fiberAll (F := F5j j) a).card : ℤ) =
        1 + etaK (F5j j) ((M2P : (F5j j)[X]).eval a) :=
    fun a => fiberAll_card_eq_eta j hj hcard a hch
  rw [E5, hsum]
  push_cast
  rw [Finset.sum_congr rfl (fun a _ => hfib a), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, hcard]
  ring

theorem E5_eq_BZ5 (j : ℕ) (hj : 1 ≤ j) : E5 j = BZ5 j := by
  have hcard := card_F5j hj
  have h1 : ((E5 j : ℤ) : ℂ) = (BZ5 j : ℂ) := by
    rw [E5_eq_sum_eta j hj, sum_etaK_M2P_eq_B5 j hj hcard, B5_eq_BZ5]
  exact_mod_cast h1

theorem E5_one : E5 1 = 2 := by
  rw [E5_eq_BZ5 1 le_rfl, BZ5_one]

theorem E5_two : E5 2 = 6 := by
  rw [E5_eq_BZ5 2 (by norm_num), BZ5_two]

/-- 点数误差的二阶递推。 -/
theorem E5_recurrence (j : ℕ) (hj : 1 ≤ j) :
    E5 (j + 2) = -2 * E5 (j + 1) - 5 * E5 j := by
  rw [E5_eq_BZ5 (j + 2) (by omega), E5_eq_BZ5 (j + 1) (by omega), E5_eq_BZ5 j hj]
  have h := BZ5_recurrence (j + 2) (by omega)
  rwa [show j + 2 - 1 = j + 1 from rfl, show j + 2 - 2 = j from rfl] at h

/-! ## 精确公式与平方根界 -/

theorem alpha_sq : (-1 + 2 * Complex.I : ℂ) ^ 2 = -2 * (-1 + 2 * Complex.I) - 5 := by
  refine Complex.ext ?_ ?_ <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> norm_num

theorem beta_sq : (-1 - 2 * Complex.I : ℂ) ^ 2 = -2 * (-1 - 2 * Complex.I) - 5 := by
  refine Complex.ext ?_ ?_ <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> norm_num

theorem alpha_pow_succ (n : ℕ) :
    (-1 + 2 * Complex.I : ℂ) ^ (n + 3) =
      -2 * (-1 + 2 * Complex.I) ^ (n + 2) - 5 * (-1 + 2 * Complex.I) ^ (n + 1) := by
  have h : n + 3 = n + 1 + 2 := by omega
  rw [h, pow_add, alpha_sq, show (-1 + 2 * Complex.I : ℂ) ^ (n + 2) =
    (-1 + 2 * Complex.I) ^ (n + 1) * (-1 + 2 * Complex.I) from by
      rw [show n + 2 = n + 1 + 1 from rfl, pow_succ]]
  ring

theorem beta_pow_succ (n : ℕ) :
    (-1 - 2 * Complex.I : ℂ) ^ (n + 3) =
      -2 * (-1 - 2 * Complex.I) ^ (n + 2) - 5 * (-1 - 2 * Complex.I) ^ (n + 1) := by
  have h : n + 3 = n + 1 + 2 := by omega
  rw [h, pow_add, beta_sq, show (-1 - 2 * Complex.I : ℂ) ^ (n + 2) =
    (-1 - 2 * Complex.I) ^ (n + 1) * (-1 - 2 * Complex.I) from by
      rw [show n + 2 = n + 1 + 1 from rfl, pow_succ]]
  ring

/-- **精确公式**：`E_j = -((-1+2i)^j + (-1-2i)^j)`。 -/
theorem E5_exact (j : ℕ) (hj : 1 ≤ j) :
    (E5 j : ℂ) = -((-1 + 2 * Complex.I) ^ j + (-1 - 2 * Complex.I) ^ j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | _ | k
    · omega
    · rw [E5_one]
      refine Complex.ext ?_ ?_ <;> simp <;> norm_num
    · rw [E5_two]
      have ha2 : (-1 + 2 * Complex.I : ℂ) ^ 2 = -3 - 4 * Complex.I := by
        refine Complex.ext ?_ ?_ <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> norm_num
      have hb2 : (-1 - 2 * Complex.I : ℂ) ^ 2 = -3 + 4 * Complex.I := by
        refine Complex.ext ?_ ?_ <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> norm_num
      rw [ha2, hb2]
      ring
    · have hrec := E5_recurrence (k + 1) (by omega)
      rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 1 = k + 2 from rfl] at hrec
      rw [hrec]
      push_cast
      rw [ih (k + 2) (by omega) (by omega), ih (k + 1) (by omega) (by omega),
        alpha_pow_succ k, beta_pow_succ k]
      ring

/-- **仿射点数精确公式**：`N_aff(5^j) = 5^j - ((-1+2i)^j + (-1-2i)^j)`。 -/
theorem Naff5_exact (j : ℕ) (hj : 1 ≤ j) :
    (Naff5 j : ℂ) = 5 ^ j - ((-1 + 2 * Complex.I) ^ j + (-1 - 2 * Complex.I) ^ j) := by
  have h := E5_exact j hj
  unfold E5 at h
  push_cast at h ⊢
  linear_combination h

/-- 前三个仿射点数：`7, 31, 103`。 -/
theorem Naff5_one : Naff5 1 = 7 := by
  have h := E5_one
  unfold E5 at h
  norm_num at h ⊢
  omega

theorem Naff5_two : Naff5 2 = 31 := by
  have h := E5_two
  unfold E5 at h
  norm_num at h ⊢
  omega

theorem Naff5_three : Naff5 3 = 103 := by
  have h := E5_recurrence 1 le_rfl
  rw [E5_one, E5_two] at h
  have h3 : E5 3 = -22 := by
    have h' := h
    norm_num at h'
    exact h'
  have h4 : (Naff5 3 : ℤ) - 125 = -22 := by
    unfold E5 at h3
    simpa using h3
  have hz : (Naff5 3 : ℤ) = 103 := by linarith
  exact_mod_cast hz

/-- **双侧平方根界**：`E_j² ≤ 4·5^j`。 -/
theorem E5_sq_bound (j : ℕ) (hj : 1 ≤ j) :
    (E5 j : ℝ) ^ 2 ≤ 4 * 5 ^ j := by
  have hconj : (-1 - 2 * Complex.I : ℂ) = starRingEnd ℂ (-1 + 2 * Complex.I) := by
    rw [map_add, map_neg, map_one, map_mul, map_ofNat, Complex.conj_I]
    ring
  have hz : (E5 j : ℂ) = -(2 * (((-1 + 2 * Complex.I) ^ j).re : ℂ)) := by
    rw [E5_exact j hj, hconj, ← map_pow, Complex.add_conj]
    push_cast
    ring
  have hreal : (E5 j : ℝ) = -2 * ((-1 + 2 * Complex.I) ^ j).re := by
    have h' : ((E5 j : ℝ) : ℂ) = ((-2 * ((-1 + 2 * Complex.I) ^ j).re : ℝ) : ℂ) := by
      push_cast
      rw [hz]
      ring
    exact_mod_cast h'
  have hsq : (E5 j : ℝ) ^ 2 = 4 * (((-1 + 2 * Complex.I) ^ j).re) ^ 2 := by
    rw [hreal]
    ring
  have h1 : (((-1 + 2 * Complex.I) ^ j).re) ^ 2 ≤ Complex.normSq ((-1 + 2 * Complex.I) ^ j) := by
    simpa [pow_two] using Complex.re_sq_le_normSq ((-1 + 2 * Complex.I) ^ j)
  have h2 : Complex.normSq ((-1 + 2 * Complex.I) ^ j) = 5 ^ j := by
    rw [map_pow]
    congr 1
    simp [Complex.normSq_apply]
    norm_num
  rw [h2] at h1
  rw [hsq]
  linarith

end FormalDerivativeRiemann
