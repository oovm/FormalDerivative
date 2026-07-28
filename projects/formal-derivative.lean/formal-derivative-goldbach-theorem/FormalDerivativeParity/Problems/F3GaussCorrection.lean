import FormalDerivativeParity.Problems.F3LinearJointCount

/-!
# 线性层修正项的精确求值：$W=G(\psi_1-\psi_2)$

$n=3^k$。本模块把块19的三重和
$$W=\sum_{\operatorname{Tr}\beta=1}\tilde\chi(\beta(\beta-1)(\beta-2))$$
精确算成高斯和与 $\psi$ 值之积。三个步骤：

* `norm_eq_of_cube_sub_eq_base`：若 $s^3-s=d\in\mathbb F_3^\times$，则范数
  $N(s)=d$。证明用范数的乘积公式：共轭 $s^{3^i}=s+i\cdot d$ 每三个一组，
  每组的乘积恰为 $s^3-s$；
* `frobDiffAdj_eq_base_iff`：$D^*s\in\mathbb F_3$ 的纤维就是 $D$-纤维，
  因此 `card_filter_frobDiffAdj_eq_base` 给出每条纤维恰三个元素；
  再由 `image_frobDiff_eq_traceZero`（$D$ 的像为迹零超平面、基数 $3^{n-1}$）
  得到每条纤维非空；
* `sum_V_chiTilde_psi`：在 $V=\{D^*s\in\mathbb F_3\}$ 上按底域常值分块，
  零纤维贡献 $\sum_a\eta(a)=0$，非零纤维 $c$ 上 $\tilde\chi=\eta(-c)$ 常定
  且每块三点，合计 $-3(\psi_1-\psi_2)$。

代回 `tripleSum_eq_V_sum` 并用 $G^2=-3^n$ 即得 $W=G(\psi_1-\psi_2)$。
-/

open Polynomial

set_option linter.style.haveILetI false

namespace FormalDerivativeParity

attribute [local instance] Classical.propDecidable

private abbrev L3 (n : ℕ) := FiniteField.Extension (ZMod 3) 3 n

private lemma two_mul_two_zmod3 : (2 : ZMod 3) * 2 = 1 := by decide

private lemma two_eq_neg_one_zmod3 : (2 : ZMod 3) = -1 := by decide

private lemma zero_sub_one_zmod3 : (0 : ZMod 3) - 1 = 2 := by decide

private lemma one_ne_zero_zmod3 : (1 : ZMod 3) ≠ 0 := by decide

private lemma two_ne_zero_zmod3 : (2 : ZMod 3) ≠ 0 := by decide

private lemma neg_two_eq_one_zmod3 : (-2 : ZMod 3) = 1 := by decide

/-- $D^*s=-D(s^{3^{n-1}})$。 -/
theorem frobDiffAdj_eq_neg_frobDiff_pow {n : ℕ} [NeZero n] [Fintype (L3 n)] (s : L3 n) :
    frobDiffAdj s = -frobDiff (s ^ 3 ^ (n - 1)) := by
  have hs : s ^ (3 ^ n) = s := by
    have h := FiniteField.pow_card s
    rwa [card_extension_zmod3] at h
  have hmul : (s ^ 3 ^ (n - 1)) ^ 3 = s ^ (3 ^ n) := by
    rw [← pow_mul]
    congr 1
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
  unfold frobDiffAdj frobDiff
  rw [hmul, hs]
  ring

/-- 由 $s^3-s=d$ 出发，Frobenius 迭代：$s^{3^i}=s+i\cdot d$。 -/
theorem pow_frobenius_eq_add_mul {n : ℕ} [NeZero n] {s : L3 n} {d : ZMod 3}
    (h : s ^ 3 - s = algebraMap (ZMod 3) (L3 n) d) (i : ℕ) :
    s ^ 3 ^ i = s + algebraMap (ZMod 3) (L3 n) ((i : ZMod 3) * d) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, pow_mul, ih, add_pow_char]
      rw [show (algebraMap (ZMod 3) (L3 n) ((i : ZMod 3) * d)) ^ 3 =
          algebraMap (ZMod 3) (L3 n) ((i : ZMod 3) * d) from by
        rw [← map_pow, zmod3_cube_self]]
      rw [show s ^ 3 = s + algebraMap (ZMod 3) (L3 n) d from by linear_combination h]
      have hstep : algebraMap (ZMod 3) (L3 n) d +
          algebraMap (ZMod 3) (L3 n) ((i : ZMod 3) * d) =
          algebraMap (ZMod 3) (L3 n) (((i + 1 : ℕ) : ZMod 3) * d) := by
        rw [← map_add]
        congr 1
        push_cast
        ring
      linear_combination hstep

/-- **三次关系的范数**：$s^3-s=d\ne0$ 时 $N(s)=d$。 -/
theorem norm_eq_of_cube_sub_eq_base {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) {d : ZMod 3} (hd : d ≠ 0) {s : L3 n}
    (h : s ^ 3 - s = algebraMap (ZMod 3) (L3 n) d) :
    Algebra.norm (ZMod 3) s = d := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hfr : Module.finrank (ZMod 3) (L3 n) = n := by
    have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
    simpa using this
  have h3card : Nat.card (ZMod 3) = 3 := by
    rw [Nat.card_eq_fintype_card, ZMod.card]
  -- 三因子块的乘积恒等式
  have htriple : ∀ j : ℕ,
      (s + algebraMap (ZMod 3) (L3 n) (((3 * j : ℕ) : ZMod 3) * d)) *
      (s + algebraMap (ZMod 3) (L3 n) (((3 * j + 1 : ℕ) : ZMod 3) * d)) *
      (s + algebraMap (ZMod 3) (L3 n) (((3 * j + 2 : ℕ) : ZMod 3) * d)) =
        s ^ 3 - s := by
    intro j
    have h0c : (((3 * j : ℕ) : ZMod 3)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have h1c : (((3 * j + 1 : ℕ) : ZMod 3)) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self,
        zero_mul, zero_add]
    have h2c : (((3 * j + 2 : ℕ) : ZMod 3)) = 2 := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
      exact Nat.cast_ofNat
    have h0 : (((3 * j : ℕ) : ZMod 3) * d) = 0 := by rw [h0c, zero_mul]
    have h1 : (((3 * j + 1 : ℕ) : ZMod 3) * d) = d := by rw [h1c, one_mul]
    have h2 : (((3 * j + 2 : ℕ) : ZMod 3) * d) = -d := by
      rw [h2c, two_eq_neg_one_zmod3, neg_one_mul]
    have hd2 : d * d = 1 := by
      rcases zmod3_eq_zero_one_two d with h0 | h0 | h0
      · exact absurd h0 hd
      · rw [h0]; exact one_mul 1
      · rw [h0]; exact two_mul_two_zmod3
    have hA2 : algebraMap (ZMod 3) (L3 n) d ^ 2 = 1 := by
      rw [pow_two, ← map_mul, hd2, map_one]
    rw [h0, h1, h2, map_zero, map_neg, add_zero]
    calc s * (s + algebraMap (ZMod 3) (L3 n) d) * (s + -(algebraMap (ZMod 3) (L3 n) d))
        = s * (s ^ 2 - algebraMap (ZMod 3) (L3 n) d ^ 2) := by ring
      _ = s * (s ^ 2 - 1) := by rw [hA2]
      _ = s ^ 3 - s := by ring
  -- 每三个因子贡献一次 $s^3-s$
  have hprod3 : ∀ m : ℕ,
      (∏ i ∈ Finset.range (3 * m),
          (s + algebraMap (ZMod 3) (L3 n) ((i : ZMod 3) * d))) =
        (s ^ 3 - s) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hmul : 3 * (m + 1) = 3 * m + 3 := Nat.mul_succ 3 m
        rw [hmul, Finset.prod_range_add, ih]
        have hthree : (∏ x ∈ Finset.range 3,
              (s + algebraMap (ZMod 3) (L3 n) (((3 * m + x : ℕ) : ZMod 3) * d))) =
            (s + algebraMap (ZMod 3) (L3 n) (((3 * m : ℕ) : ZMod 3) * d)) *
            (s + algebraMap (ZMod 3) (L3 n) (((3 * m + 1 : ℕ) : ZMod 3) * d)) *
            (s + algebraMap (ZMod 3) (L3 n) (((3 * m + 2 : ℕ) : ZMod 3) * d)) := by
          have hr : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
          rw [hr]
          rw [Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
            Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
            Finset.prod_singleton, Nat.add_zero]
          ring_nf
        rw [hthree, htriple m, pow_succ]
        ring
  -- 次数分解
  have h3 : 3 ∣ n := by
    rw [hn]
    refine ⟨3 ^ (k - 1), ?_⟩
    have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk', pow_succ]
    exact (mul_comm _ _).symm
  have hndiv : n / 3 = 3 ^ (k - 1) := by
    rw [hn]
    have h := Nat.pow_div (x := 3) (m := k) (n := 1) hk (by norm_num : 0 < 3)
    simpa using h
  have hodd : Odd (n / 3) := by
    rw [hndiv]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  have hnum : n = 3 * (n / 3) := (Nat.mul_div_cancel' h3).symm
  have hrange : Finset.range n = Finset.range (3 * (n / 3)) := by
    conv_lhs => rw [hnum]
  -- 幂指数为奇数时 $d^{n/3}=d$
  have hdpow : d ^ (n / 3) = d := by
    obtain ⟨j, hj⟩ := hodd
    rw [hj, pow_succ, pow_mul]
    rcases zmod3_eq_zero_one_two d with h0 | h0 | h0
    · exact absurd h0 hd
    · rw [h0, one_pow, one_pow, one_mul]
    · rw [h0]
      have h22 : (2 : ZMod 3) ^ 2 = 1 := by rw [pow_two]; exact two_mul_two_zmod3
      rw [h22, one_pow, one_mul]
  -- 乘积化简为 $d$
  have hprodEq : (∏ i ∈ Finset.range n,
      (s + algebraMap (ZMod 3) (L3 n) ((i : ZMod 3) * d))) =
      algebraMap (ZMod 3) (L3 n) d := by
    rw [hrange, hprod3 (n / 3), h, ← map_pow, hdpow]
  -- 范数的乘积公式
  have hnorm := FiniteField.algebraMap_norm_eq_prod_pow (K := ZMod 3) (L := L3 n) s
  rw [hfr, h3card] at hnorm
  apply (algebraMap (ZMod 3) (L3 n)).injective
  rw [hnorm, Finset.prod_congr rfl (fun i _ => pow_frobenius_eq_add_mul h i)]
  exact hprodEq

/-- $D^*s=c\ne0$ 时 $N(s)=-c$。 -/
theorem norm_eq_neg_of_frobDiffAdj_eq_base {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) {c : ZMod 3} (hc : c ≠ 0) {s : L3 n}
    (h : frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c) :
    Algebra.norm (ZMod 3) s = -c := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  have hs : s ^ (3 ^ n) = s := by
    have hc' := FiniteField.pow_card s
    rwa [card_extension_zmod3] at hc'
  have hmul : (s ^ 3 ^ (n - 1)) ^ 3 = s ^ (3 ^ n) := by
    rw [← pow_mul]
    congr 1
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
  have hpow : s ^ 3 ^ (n - 1) = s + algebraMap (ZMod 3) (L3 n) c := by
    unfold frobDiffAdj at h
    linear_combination h
  have hcube := congrArg (fun x : L3 n => x ^ 3) hpow
  rw [add_pow_char] at hcube
  rw [hmul, hs] at hcube
  rw [show (algebraMap (ZMod 3) (L3 n) c) ^ 3 = algebraMap (ZMod 3) (L3 n) c from by
    rw [← map_pow, zmod3_cube_self]] at hcube
  have hcub : s ^ 3 - s = algebraMap (ZMod 3) (L3 n) (-c) := by
    have hthis : s = s ^ 3 + algebraMap (ZMod 3) (L3 n) c := hcube
    rw [map_neg]
    linear_combination -hthis
  exact norm_eq_of_cube_sub_eq_base hk hn (neg_ne_zero.mpr hc) hcub

/-- $\mathbb F_3$ 元素的 $3^m$ 次幂回到自身。 -/
theorem zmod3_pow_three_pow (a : ZMod 3) (m : ℕ) : a ^ 3 ^ m = a := by
  induction m with
  | zero => rw [pow_zero, pow_one]
  | succ m ih => rw [pow_succ, pow_mul, ih, zmod3_cube_self]

/-- 底域元素的 $D^*$ 为零。 -/
theorem frobDiffAdj_algebraMap {n : ℕ} [NeZero n] (a : ZMod 3) :
    frobDiffAdj (algebraMap (ZMod 3) (L3 n) a) = 0 := by
  unfold frobDiffAdj
  rw [← map_pow, zmod3_pow_three_pow a (n - 1), sub_self]

/-- $D^*s=c\in\mathbb F_3$ 当且仅当 $Ds=-c$。 -/
theorem frobDiffAdj_eq_base_iff {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (s : L3 n) (c : ZMod 3) :
    frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c ↔
      frobDiff s = algebraMap (ZMod 3) (L3 n) (-c) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  haveI : CharP (L3 n) 3 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 3) (L3 n)).injective 3
  have hs : s ^ (3 ^ n) = s := by
    have h := FiniteField.pow_card s
    rwa [card_extension_zmod3] at h
  have hmul : (s ^ 3 ^ (n - 1)) ^ 3 = s ^ (3 ^ n) := by
    rw [← pow_mul]
    congr 1
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
  constructor
  · intro h
    have hpow : s ^ 3 ^ (n - 1) = s + algebraMap (ZMod 3) (L3 n) c := by
      unfold frobDiffAdj at h
      linear_combination h
    have hcube := congrArg (fun x : L3 n => x ^ 3) hpow
    rw [add_pow_char] at hcube
    rw [hmul, hs] at hcube
    rw [show (algebraMap (ZMod 3) (L3 n) c) ^ 3 = algebraMap (ZMod 3) (L3 n) c from by
      rw [← map_pow, zmod3_cube_self]] at hcube
    unfold frobDiff
    rw [map_neg]
    linear_combination -hcube
  · intro h
    have hiter := pow_frobenius_eq_add_mul (s := s) (d := -c) (by
      unfold frobDiff at h
      linear_combination h) (n - 1)
    have hn3 : ((n : ℕ) : ZMod 3) = 0 := by
      rw [hn, Nat.cast_pow, ZMod.natCast_self]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
      rw [pow_succ, mul_zero]
    have hn1 : ((n - 1 : ℕ) : ZMod 3) = 2 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)), hn3]
      exact zero_sub_one_zmod3
    have hnc : ((n - 1 : ℕ) : ZMod 3) * (-c) = c := by
      rw [hn1, two_eq_neg_one_zmod3]
      ring
    rw [hnc] at hiter
    unfold frobDiffAdj
    linear_combination hiter

/-- 非空 $D$-纤维恰有三个元素。 -/
theorem card_fiber_frobDiff {n : ℕ} [NeZero n] [Fintype (L3 n)] {x : L3 n}
    (hx : ∃ β, frobDiff β = x) :
    ((Finset.univ : Finset (L3 n)).filter (fun β => frobDiff β = x)).card = 3 := by
  classical
  obtain ⟨β₀, hβ₀⟩ := hx
  set e : ZMod 3 → L3 n := fun a => β₀ + algebraMap (ZMod 3) (L3 n) a with he
  have hinj : Function.Injective e := by
    intro a b hab
    have h : algebraMap (ZMod 3) (L3 n) a = algebraMap (ZMod 3) (L3 n) b := by
      simpa [he] using add_left_cancel hab
    exact (algebraMap (ZMod 3) (L3 n)).injective h
  have himage : ∀ a : ZMod 3,
      e a ∈ (Finset.univ : Finset (L3 n)).filter (fun β => frobDiff β = x) := by
    intro a
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show frobDiff (β₀ + algebraMap (ZMod 3) (L3 n) a) = x
    have hzero : frobDiff (algebraMap (ZMod 3) (L3 n) a) = 0 :=
      (frobDiff_eq_zero_iff _).mpr ⟨a, rfl⟩
    rw [frobDiff_add, hzero, add_zero]
    exact hβ₀
  have hsucc : (Finset.univ.image e) =
      (Finset.univ : Finset (L3 n)).filter (fun β => frobDiff β = x) := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      exact himage a
    · intro β hβ
      obtain ⟨-, hβx⟩ := Finset.mem_filter.mp hβ
      have hmem : β - β₀ ∈ Set.range (algebraMap (ZMod 3) (L3 n)) :=
        (frobDiff_eq_iff_sub_mem_base β β₀).mp (by rw [hβx, hβ₀])
      obtain ⟨a, ha⟩ := hmem
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
      rw [he]
      show β₀ + algebraMap (ZMod 3) (L3 n) a = β
      rw [ha]
      ring
  rw [← hsucc, Finset.card_image_of_injective _ hinj]
  simp [ZMod.card]

/-- $D$ 的像的基数：$3^{n-1}$。 -/
theorem card_image_frobDiff {n : ℕ} [NeZero n] [Fintype (L3 n)] :
    ((Finset.univ : Finset (L3 n)).image (frobDiff)).card = 3 ^ (n - 1) := by
  classical
  have hmaps : Set.MapsTo (frobDiff (n := n)) ↑(Finset.univ : Finset (L3 n))
      ↑((Finset.univ : Finset (L3 n)).image frobDiff) :=
    fun β _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hsum := Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber : ∀ x ∈ (Finset.univ : Finset (L3 n)).image frobDiff,
      {a ∈ (Finset.univ : Finset (L3 n)) | frobDiff a = x}.card = 3 := by
    intro x hx
    obtain ⟨β₀, -, hβ₀⟩ := Finset.mem_image.mp hx
    exact card_fiber_frobDiff ⟨β₀, hβ₀⟩
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    card_extension_zmod3] at hsum
  have h3n : (3 : ℕ) ^ n = 3 ^ (n - 1) * 3 := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
  rw [h3n] at hsum
  exact (Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 3) hsum).symm

/-- 迹零超平面的基数。 -/
theorem card_traceZero {n : ℕ} [NeZero n] [Fintype (L3 n)] (hn : 0 < n) :
    ((Finset.univ : Finset (L3 n)).filter
      (fun β => Algebra.trace (ZMod 3) (L3 n) β = 0)).card = 3 ^ (n - 1) := by
  classical
  obtain ⟨β₀, hβ₀⟩ := trace_surjective_zmod3 hn (1 : ZMod 3)
  have hone : ((Finset.univ : Finset (L3 n)).filter
      (fun β => Algebra.trace (ZMod 3) (L3 n) β = 1)) = traceOneSet n := by
    ext β
    simp [traceOneSet]
  rw [← card_traceOneSet hn, ← hone]
  refine Finset.card_nbij' (fun β => β + β₀) (fun γ => γ - β₀) ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hβ ⊢
    rw [map_add, hβ, hβ₀]
    norm_num
  · intro γ hγ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hγ ⊢
    rw [map_sub, hγ, hβ₀]
    norm_num
  · intro β _
    ring
  · intro γ _
    ring

/-- $D$ 的像恰为迹零超平面。 -/
theorem image_frobDiff_eq_traceZero {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hn : n = 3 ^ k) :
    (Finset.univ : Finset (L3 n)).image (frobDiff) =
      (Finset.univ : Finset (L3 n)).filter
        (fun β => Algebra.trace (ZMod 3) (L3 n) β = 0) := by
  classical
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  have hsub : (Finset.univ.image (frobDiff (n := n))) ⊆
      (Finset.univ : Finset (L3 n)).filter
        (fun β => Algebra.trace (ZMod 3) (L3 n) β = 0) := by
    intro x hx
    obtain ⟨β, -, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show Algebra.trace (ZMod 3) (L3 n) (frobDiff β) = 0
    unfold frobDiff
    rw [map_sub, trace_frobenius_three hnpos]
    ring
  exact Finset.eq_of_subset_of_card_le hsub (by
    rw [card_image_frobDiff, card_traceZero hnpos])

/-- 每个底域常值都是某个 $D\beta$。 -/
theorem exists_frobDiff_eq_base {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (c : ZMod 3) :
    ∃ β, frobDiff β = algebraMap (ZMod 3) (L3 n) c := by
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  have h3 : 3 ∣ n := by
    rw [hn]
    refine ⟨3 ^ (k - 1), ?_⟩
    have hk' : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hk', pow_succ]
    exact (mul_comm _ _).symm
  have hmem : algebraMap (ZMod 3) (L3 n) c ∈
      (Finset.univ : Finset (L3 n)).filter
        (fun β => Algebra.trace (ZMod 3) (L3 n) β = 0) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact trace_algebraMap_eq_zero_of_three_dvd h3 c
  rw [← image_frobDiff_eq_traceZero hn] at hmem
  obtain ⟨β, -, hβ⟩ := Finset.mem_image.mp hmem
  exact ⟨β, hβ⟩

/-- $D^*$-纤维的基数也是三。 -/
theorem card_filter_frobDiffAdj_eq_base {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (c : ZMod 3) :
    ((Finset.univ : Finset (L3 n)).filter
      (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c)).card = 3 := by
  have hset : (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c) =
      (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiff s = algebraMap (ZMod 3) (L3 n) (-c)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact frobDiffAdj_eq_base_iff hk hn s c
  rw [hset]
  exact card_fiber_frobDiff (exists_frobDiff_eq_base hk hn (-c))

/-- $V$ 上的特征和：$\sum_{D^*s\in\mathbb F_3}\tilde\chi(s)\psi(a_s)=-3(\psi_1-\psi_2)$。 -/
theorem sum_V_chiTilde_psi {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) (a : L3 n → ZMod 3)
    (ha : ∀ s, frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) →
      algebraMap (ZMod 3) (L3 n) (a s) = frobDiffAdj s) :
    (∑ s ∈ (Finset.univ.filter (fun s : L3 n =>
        frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)))),
      chiTilde s * psi (a s)) = -3 * (psi 1 - psi 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hfr : Module.finrank (ZMod 3) (L3 n) = n := by
    have := FiniteField.finrank_zmod_extension (k := ZMod 3) (p := 3) (n := n)
    simpa using this
  have hUnion : (Finset.univ : Finset (L3 n)).filter
      (fun s => frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n))) =
      Finset.univ.biUnion (fun c : ZMod 3 =>
        (Finset.univ : Finset (L3 n)).filter
          (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c)) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨-, ⟨c, hc⟩⟩
      refine ⟨c, Finset.mem_univ _, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩
    · rintro ⟨c, -, hc⟩
      obtain ⟨-, hc'⟩ := Finset.mem_filter.mp hc
      exact ⟨Finset.mem_univ _, ⟨c, hc'.symm⟩⟩
  have hStep : (∑ s ∈ (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n))),
        chiTilde s * psi (a s)) =
      ∑ c : ZMod 3, ∑ s ∈ (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c),
        chiTilde s * psi (a s) := by
    rw [hUnion]
    exact Finset.sum_biUnion (by
      intro c _ c' _ hne
      show Disjoint
        ((Finset.univ : Finset (L3 n)).filter
          (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c))
        ((Finset.univ : Finset (L3 n)).filter
          (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c'))
      rw [Finset.disjoint_iff_ne]
      intro s hsc s' hsc' hss
      rw [hss] at hsc
      obtain ⟨-, h1⟩ := Finset.mem_filter.mp hsc
      obtain ⟨-, h2⟩ := Finset.mem_filter.mp hsc'
      exact hne ((algebraMap (ZMod 3) (L3 n)).injective (h1.symm.trans h2)))
  -- 零纤维
  have hT0 : (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) 0) =
      (Finset.univ : Finset (ZMod 3)).image (algebraMap (ZMod 3) (L3 n)) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hs⟩
      rw [frobDiffAdj_eq_base_iff hk hn s 0, neg_zero, map_zero] at hs
      have h3 : s ^ 3 = s := by
        have h := hs
        unfold frobDiff at h
        linear_combination h
      obtain ⟨a, ha⟩ := (pow_three_eq_self_iff_mem_base s).mp h3
      exact ⟨a, Finset.mem_univ _, ha⟩
    · rintro ⟨a, -, ha⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      subst ha
      rw [frobDiffAdj_algebraMap, map_zero]
  have h0 : (∑ s ∈ (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) 0),
        chiTilde s * psi (a s)) = 0 := by
    rw [hT0, Finset.sum_image (f := fun s => chiTilde s * psi (a s))
      (fun x _ y _ hxy => (algebraMap (ZMod 3) (L3 n)).injective hxy)]
    have hpsi : ∀ ar : ZMod 3, psi (a (algebraMap (ZMod 3) (L3 n) ar)) = 1 := by
      intro ar
      have hmem : frobDiffAdj (algebraMap (ZMod 3) (L3 n) ar) ∈
          Set.range (algebraMap (ZMod 3) (L3 n)) :=
        ⟨0, by rw [frobDiffAdj_algebraMap, map_zero]⟩
      have hzero : algebraMap (ZMod 3) (L3 n) (a (algebraMap (ZMod 3) (L3 n) ar)) = 0 := by
        rw [ha _ hmem, frobDiffAdj_algebraMap]
      have haz : a (algebraMap (ZMod 3) (L3 n) ar) = 0 :=
        (algebraMap (ZMod 3) (L3 n)).injective (by rw [hzero, map_zero])
      rw [haz, psi_zero]
    have hchi : ∀ ar : ZMod 3, chiTilde (algebraMap (ZMod 3) (L3 n) ar) = eta ar := by
      intro ar
      have hN : Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (L3 n) ar) = ar ^ n := by
        rw [Algebra.norm_algebraMap, hfr]
      show eta (Algebra.norm (ZMod 3) (algebraMap (ZMod 3) (L3 n) ar)) = eta ar
      rw [hN, hn, zmod3_pow_three_pow ar k]
    simp only [hpsi, mul_one, hchi]
    rw [sum_ZMod_three, eta_zero, eta_one, eta_two]
    ring
  -- 非零纤维
  have hfib : ∀ c : ZMod 3, c ≠ 0 →
      (∑ s ∈ (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c),
        chiTilde s * psi (a s)) = 3 * (eta (-c) * psi c) := by
    intro c hc
    have hconst : ∀ s ∈ (Finset.univ : Finset (L3 n)).filter
        (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c),
        chiTilde s * psi (a s) = eta (-c) * psi c := by
      intro s hs
      obtain ⟨-, hs⟩ := Finset.mem_filter.mp hs
      have hnorm : Algebra.norm (ZMod 3) s = -c :=
        norm_eq_neg_of_frobDiffAdj_eq_base hk hn hc hs
      have hchi : chiTilde s = eta (-c) := by
        show eta (Algebra.norm (ZMod 3) s) = eta (-c)
        rw [hnorm]
      have hpsi : psi (a s) = psi c := by
        have haeq : a s = c := (algebraMap (ZMod 3) (L3 n)).injective (by
          rw [ha s ⟨c, hs.symm⟩, hs])
        rw [haeq]
      rw [hchi, hpsi]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_filter_frobDiffAdj_eq_base hk hn c]
    norm_num
  rw [hStep, sum_ZMod_three (fun c => ∑ s ∈ (Finset.univ : Finset (L3 n)).filter
      (fun s => frobDiffAdj s = algebraMap (ZMod 3) (L3 n) c),
      chiTilde s * psi (a s)), h0,
    hfib 1 one_ne_zero_zmod3, hfib 2 two_ne_zero_zmod3]
  have hn1 : (-1 : ZMod 3) = 2 := two_eq_neg_one_zmod3.symm
  have hn2 : (-2 : ZMod 3) = 1 := neg_two_eq_one_zmod3
  rw [hn1, hn2, eta_two, eta_one]
  ring

/-- **$W$ 的精确高斯和值**：$W=G(\psi_1-\psi_2)$。 -/
theorem tripleSum_eq_gaussSum_mul {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) :
    (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) =
      gaussSum (n := n) * (psi 1 - psi 2) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  classical
  have hnpos : 0 < n := by
    rw [hn]
    exact pow_pos (by norm_num) k
  have hodd : Odd n := by
    rw [hn]
    exact (show Odd 3 from ⟨1, by norm_num⟩).pow
  set a : L3 n → ZMod 3 := fun s =>
    if h : frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) then h.choose else 0
    with hadef
  have ha : ∀ s, frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) →
      algebraMap (ZMod 3) (L3 n) (a s) = frobDiffAdj s := by
    intro s h
    show algebraMap (ZMod 3) (L3 n)
      (if h' : frobDiffAdj s ∈ Set.range (algebraMap (ZMod 3) (L3 n)) then h'.choose else 0) =
      frobDiffAdj s
    rw [dite_eq_left h]
    exact h.choose_spec
  have hW := tripleSum_eq_V_sum hk hn a ha
  rw [sum_V_chiTilde_psi hk hn a ha] at hW
  have hG : gaussSum (n := n) ≠ 0 := by
    intro h0
    have hsq := gaussSum_sq_neg (n := n) hnpos hodd
    rw [h0, zero_mul] at hsq
    have h3 : ((3 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    exact h3 (neg_eq_zero.mp hsq.symm)
  have hcoef : (3 ^ (n - 1) : ℂ) * (gaussSum (n := n))⁻¹ * (-3) = gaussSum (n := n) := by
    have h3n : (3 ^ (n - 1) : ℂ) * 3 = 3 ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))]
    have hG2 := gaussSum_sq_neg (n := n) hnpos hodd
    calc (3 ^ (n - 1) : ℂ) * (gaussSum (n := n))⁻¹ * (-3)
        = -((3 ^ (n - 1) : ℂ) * 3) * (gaussSum (n := n))⁻¹ := by ring
      _ = -(3 ^ n : ℂ) * (gaussSum (n := n))⁻¹ := by rw [h3n]
      _ = (gaussSum (n := n) * gaussSum (n := n)) * (gaussSum (n := n))⁻¹ := by
          rw [hG2]
      _ = gaussSum (n := n) := by
          rw [mul_assoc, mul_inv_cancel₀ hG, mul_one]
  calc (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2)))
      = (3 ^ (n - 1) : ℂ) * (gaussSum (n := n))⁻¹ * (-3 * (psi 1 - psi 2)) := hW
    _ = ((3 ^ (n - 1) : ℂ) * (gaussSum (n := n))⁻¹ * (-3)) * (psi 1 - psi 2) := by ring
    _ = gaussSum (n := n) * (psi 1 - psi 2) := by rw [hcoef]

/-- **$W=3S_G$**：即 `linearBadUnionCorrection` 中的 $S_G=\frac G3(\psi_1-\psi_2)$。 -/
theorem tripleSum_eq_three_mul_gaussCorrection {n k : ℕ} [NeZero n] [Fintype (L3 n)]
    (hk : 0 < k) (hn : n = 3 ^ k) :
    (∑ β ∈ traceOneSet n, chiTilde (β * (β - 1) * (β - 2))) =
      3 * ((gaussSum (n := n)) / 3 * (psi 1 - psi 2)) := by
  rw [tripleSum_eq_gaussSum_mul hk hn]
  ring

end FormalDerivativeParity
