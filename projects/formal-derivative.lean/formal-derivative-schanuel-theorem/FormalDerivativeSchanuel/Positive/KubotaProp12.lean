import FormalDerivativeSchanuel.Positive.KubotaLinearize
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Kubota–Pellarin 扭转引理（第四层：命题 1.2 的系数层）

Pellarin（2007）命题 1.2 消去命题 1.1 中的 `B^p` 项并给出固定域系数。其核心是
「扭转在最高次单项式上的系数公式」：

`[X^λ] P^σ(AX+B) = σ(P.coeff λ) · ∏ A_i^{λ_i}`（`|λ| = deg P`）。

本文件先交付该系数层的单变量与乘积形式：线性因子 `lin_i = A_iX_i + B_i` 的
最高系数、`lin^e` 的拆项（次数界），以及多变量乘积的最高系数。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Kubota

open MvPolynomial

variable {U : Type*} [Field U]
variable {ι : Type*}

/-! ## 线性因子 -/

/-- 线性因子 `A_i X_i + B_i`。 -/
noncomputable def lin (A B : ι → U) (i : ι) : MvPolynomial ι U :=
  MvPolynomial.C (A i) * MvPolynomial.X i + MvPolynomial.C (B i)

theorem twist_X_eq_lin (σ : U ≃+* U) (A B : ι → U) (i : ι) :
    twist σ A B (MvPolynomial.X i) = lin A B i := by
  rw [twist_X, lin]

/-- 线性因子的总次数 ≤ 1。 -/
theorem totalDegree_lin_le (A B : ι → U) (i : ι) : (lin A B i).totalDegree ≤ 1 := by
  classical
  show (MvPolynomial.C (A i) * MvPolynomial.X i + MvPolynomial.C (B i)).totalDegree ≤ 1
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.C_mul_X_eq_monomial]
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    simp
  · rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le 1

/-- `lin^e` 的总次数 ≤ `e`。 -/
theorem totalDegree_lin_pow_le (A B : ι → U) (i : ι) (e : ℕ) :
    (lin A B i ^ e).totalDegree ≤ e := by
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc e * (lin A B i).totalDegree ≤ e * 1 := Nat.mul_le_mul_left e (totalDegree_lin_le A B i)
    _ = e := mul_one e

/-! ## 单变量最高系数 -/

/-- **单变量最高系数**：`[X_j^e] (A_jX_j+B_j)^e = A_j^e`。 -/
theorem lin_pow_coeff_self [DecidableEq ι] (A B : ι → U) (j : ι) (e : ℕ) :
    (lin A B j ^ e).coeff (Finsupp.single j e) = A j ^ e := by
  induction e with
  | zero =>
      rw [pow_zero, Finsupp.single_zero, MvPolynomial.coeff_one]
      simp
  | succ e ih =>
      show ((MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)) ^ (e + 1)).coeff
        (Finsupp.single j (e + 1)) = A j ^ (e + 1)
      rw [pow_succ, mul_add, MvPolynomial.coeff_add]
      have hsub : Finsupp.single j (e + 1) - Finsupp.single j 1 = Finsupp.single j e := by
        ext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [Finsupp.single_eq_of_ne hi]
      have hmem : j ∈ (Finsupp.single j (e + 1)).support := by
        rw [Finsupp.mem_support_iff]
        simp
      have h1 : ((MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)) ^ e
            * (MvPolynomial.C (A j) * MvPolynomial.X j)).coeff
            (Finsupp.single j (e + 1)) = A j ^ (e + 1) := by
        rw [← mul_assoc, MvPolynomial.coeff_mul_X', if_pos hmem, hsub]
        rw [mul_comm ((MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)) ^ e)
          (MvPolynomial.C (A j)), MvPolynomial.coeff_C_mul]
        show A j * (lin A B j ^ e).coeff (Finsupp.single j e) = A j ^ (e + 1)
        rw [ih]
        ring
      have h2 : ((MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)) ^ e
            * MvPolynomial.C (B j)).coeff (Finsupp.single j (e + 1)) = 0 := by
        rw [mul_comm ((MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)) ^ e)
          (MvPolynomial.C (B j)), MvPolynomial.coeff_C_mul]
        have hzero : ((MvPolynomial.C (A j) * MvPolynomial.X j
            + MvPolynomial.C (B j)) ^ e).coeff (Finsupp.single j (e + 1)) = 0 := by
          refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
          rw [← Finsupp.degree_apply, Finsupp.degree_single]
          exact Nat.lt_succ_of_le (totalDegree_lin_pow_le A B j e)
        rw [hzero, mul_zero]
      rw [h1, h2, add_zero]

/-! ## `lin^e` 的拆项 -/

/-- **拆出最高项**：`lin_j^e = C(A_j^e)·X_j^e + R`，其中 `deg R ≤ e-1`。 -/
theorem lin_pow_eq_top_add [DecidableEq ι] (A B : ι → U) (j : ι) (e : ℕ) :
    ∃ R : MvPolynomial ι U,
      lin A B j ^ e = MvPolynomial.C (A j ^ e) * MvPolynomial.X j ^ e + R
        ∧ R.totalDegree ≤ e - 1 := by
  classical
  refine ⟨∑ k ∈ Finset.range e,
    (MvPolynomial.C (A j) * MvPolynomial.X j) ^ k * (MvPolynomial.C (B j)) ^ (e - k)
      * ((e.choose k : ℕ) : MvPolynomial ι U), ?_, ?_⟩
  · show (MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)) ^ e
      = MvPolynomial.C (A j ^ e) * MvPolynomial.X j ^ e + _
    rw [add_pow, Finset.sum_range_succ]
    have htop : (MvPolynomial.C (A j) * MvPolynomial.X j) ^ e * (MvPolynomial.C (B j)) ^ (e - e)
        * ((e.choose e : ℕ) : MvPolynomial ι U)
        = MvPolynomial.C (A j ^ e) * MvPolynomial.X j ^ e := by
      rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one, mul_pow,
        ← MvPolynomial.C_pow]
    rw [htop]
    ring
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    rw [Finset.mem_range] at hk
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine (add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl).trans ?_
    have h1 : ((MvPolynomial.C (A j) * MvPolynomial.X j) ^ k).totalDegree ≤ k := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      calc k * (MvPolynomial.C (A j) * MvPolynomial.X j).totalDegree ≤ k * 1 := by
            refine Nat.mul_le_mul_left k ?_
            rw [MvPolynomial.C_mul_X_eq_monomial]
            refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
            simp
        _ = k := mul_one k
    have h2 : (((MvPolynomial.C (B j) : MvPolynomial ι U)) ^ (e - k)).totalDegree ≤ 0 := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, mul_zero]
    have h3 : (((e.choose k : ℕ)) : MvPolynomial ι U).totalDegree = 0 :=
      MvPolynomial.totalDegree_C _
    rw [h3, add_zero]
    omega

/-! ## `degreeOf` 与支撑界 -/

/-- 线性因子在任一变量上的次数 ≤ 1。 -/
theorem degreeOf_lin_le [DecidableEq ι] (A B : ι → U) (i j : ι) : (lin A B j).degreeOf i ≤ 1 := by
  refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
  rw [max_le_iff]
  constructor
  · refine (MvPolynomial.degreeOf_C_mul_le (MvPolynomial.X j) i (A j)).trans ?_
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> simp
  · rw [MvPolynomial.degreeOf_C]
    exact Nat.zero_le 1

/-- 线性因子在 `i ≠ j` 上的次数为 0。 -/
theorem degreeOf_lin_of_ne [DecidableEq ι] (A B : ι → U) {i j : ι} (h : i ≠ j) :
    (lin A B j).degreeOf i = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
  rw [max_le_iff]
  constructor
  · refine (MvPolynomial.degreeOf_C_mul_le (MvPolynomial.X j) i (A j)).trans ?_
    rw [MvPolynomial.degreeOf_X]
    simp [h]
  · rw [MvPolynomial.degreeOf_C]

/-! ## Finsupp 单点算术 -/

theorem sum_smul_single_insert [DecidableEq ι] {j : ι} {s : Finset ι} (hj : j ∉ s) (e : ι → ℕ) :
    (∑ i ∈ insert j s, e i • Finsupp.single i 1)
      = Finsupp.single j (e j) + ∑ i ∈ s, e i • Finsupp.single i 1 := by
  rw [Finset.sum_insert hj]
  congr 1
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

theorem sum_smul_single_apply_notMem [DecidableEq ι] {j : ι} (e : ι → ℕ) :
    ∀ (s : Finset ι), j ∉ s → (∑ i ∈ s, e i • Finsupp.single i 1) j = 0 := by
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      intro hj
      rw [Finset.sum_insert ha, Finsupp.add_apply]
      have h1 : a ≠ j := fun h => hj (h ▸ Finset.mem_insert_self a s)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne (Ne.symm h1),
        ih (fun h => hj (Finset.mem_insert_of_mem h)), add_zero]

theorem add_tsub_single_sum [DecidableEq ι] {j : ι} {s : Finset ι} (hj : j ∉ s) (e : ι → ℕ) :
    (Finsupp.single j (e j) + ∑ i ∈ s, e i • Finsupp.single i 1) - Finsupp.single j (e j)
      = ∑ i ∈ s, e i • Finsupp.single i 1 := by
  ext i
  rw [Finsupp.tsub_apply, Finsupp.add_apply]
  by_cases hi : i = j
  · rw [hi, Finsupp.single_eq_same, sum_smul_single_apply_notMem e s hj, add_zero, Nat.sub_self]
  · rw [Finsupp.single_eq_of_ne hi, zero_add, Nat.sub_zero]

theorem tsub_single_add_cancel {l : ι →₀ ℕ} {j : ι} {e : ℕ}
    (h : Finsupp.single j e ≤ l) :
    l - Finsupp.single j e + Finsupp.single j e = l := by
  ext i
  rw [Finsupp.add_apply, Finsupp.tsub_apply]
  exact Nat.sub_add_cancel (h i)

theorem degree_sum_smul_single {s : Finset ι} (e : ι → ℕ) :
    (∑ i ∈ s, e i • Finsupp.single i 1).degree = ∑ i ∈ s, e i := by
  have h := map_sum Finsupp.degree (fun i => e i • Finsupp.single i 1) s
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, Finsupp.degree_single, smul_eq_mul, mul_one]

/-- 若 `f ≤ g` 且次数相等，则 `f = g`（`ℕ`-值 Finsupp）。 -/
theorem eq_of_le_of_degree_eq {f g : ι →₀ ℕ} (hle : f ≤ g) (hdeg : f.degree = g.degree) :
    f = g := by
  have hsub : g - f + f = g := by
    ext i
    rw [Finsupp.add_apply, Finsupp.tsub_apply]
    exact Nat.sub_add_cancel (hle i)
  have hd : g.degree = (g - f).degree + f.degree := by
    conv_lhs => rw [← hsub]
    rw [map_add]
  have h0 : (g - f).degree = 0 := by omega
  have hzero : g - f = 0 := (Finsupp.degree_eq_zero_iff _).mp h0
  rw [← hsub, hzero, zero_add]

/-! ## 支撑界 -/

/-- `lin_j^e` 的支撑落在 `single j e` 之下。 -/
theorem support_lin_pow_le [DecidableEq ι] (A B : ι → U) (j : ι) (e : ℕ) :
    ∀ m ∈ (lin A B j ^ e).support, m ≤ Finsupp.single j e := by
  intro m hm
  rw [Finsupp.le_iff]
  intro i _
  have hdeg : m i ≤ (lin A B j ^ e).degreeOf i := by
    rw [MvPolynomial.degreeOf_eq_sup]
    exact Finset.le_sup (f := fun m : ι →₀ ℕ => m i) hm
  by_cases hi : i = j
  · rw [hi] at hdeg ⊢
    rw [Finsupp.single_eq_same]
    refine hdeg.trans ?_
    refine (MvPolynomial.degreeOf_pow_le j _ e).trans ?_
    calc e * (lin A B j).degreeOf j ≤ e * 1 := Nat.mul_le_mul_left e (degreeOf_lin_le A B j j)
      _ = e := mul_one e
  · rw [Finsupp.single_eq_of_ne hi]
    refine hdeg.trans ?_
    refine (MvPolynomial.degreeOf_pow_le i _ e).trans ?_
    rw [degreeOf_lin_of_ne A B hi, mul_zero]

/-- 乘积的支撑落在指数和之下。 -/
theorem support_prod_lin_le [DecidableEq ι] (A B : ι → U) :
    ∀ (s : Finset ι) (e : ι → ℕ), ∀ m ∈ (∏ i ∈ s, lin A B i ^ e i).support,
      m ≤ ∑ i ∈ s, e i • Finsupp.single i 1 := by
  intro s
  induction s using Finset.induction with
  | empty =>
      intro e m hm
      have hm0 : m = 0 := by
        have hc : (1 : MvPolynomial ι U).coeff m ≠ 0 :=
          MvPolynomial.mem_support_iff.mp (by simpa using hm)
        rw [MvPolynomial.coeff_one] at hc
        by_contra hne
        exact hc (if_neg (fun h => hne h.symm))
      rw [hm0]
      simp
  | insert j s hj ih =>
      intro e m hm
      rw [Finset.prod_insert hj] at hm
      rw [sum_smul_single_insert hj e]
      have hsub := MvPolynomial.support_mul (lin A B j ^ e j) (∏ i ∈ s, lin A B i ^ e i)
      have hm' := hsub hm
      rw [Finset.mem_add] at hm'
      obtain ⟨a, ha, b, hb, hab⟩ := hm'
      rw [← hab]
      exact add_le_add (support_lin_pow_le A B j (e j) a ha) (ih e b hb)

/-! ## 乘积的最高系数 -/

/-- **乘积在指数和处的系数**：`[∏ X_i^{e_i}] ∏(A_iX_i+B_i)^{e_i} = ∏ A_i^{e_i}`。 -/
theorem prod_lin_coeff_self [DecidableEq ι] (A B : ι → U) :
    ∀ (s : Finset ι) (e : ι → ℕ),
      (∏ i ∈ s, lin A B i ^ e i).coeff (∑ i ∈ s, e i • Finsupp.single i 1)
        = ∏ i ∈ s, A i ^ e i := by
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
      intro e
      rw [Finset.prod_insert hj, sum_smul_single_insert hj e]
      rw [MvPolynomial.as_sum (∏ i ∈ s, lin A B i ^ e i), Finset.mul_sum,
        MvPolynomial.coeff_sum]
      have hterm : ∀ ν ∈ (∏ i ∈ s, lin A B i ^ e i).support,
          (lin A B j ^ e j * MvPolynomial.monomial ν ((∏ i ∈ s, lin A B i ^ e i).coeff ν)).coeff
              (Finsupp.single j (e j) + ∑ i ∈ s, e i • Finsupp.single i 1)
            = if ν = ∑ i ∈ s, e i • Finsupp.single i 1 then A j ^ e j
                * (∏ i ∈ s, lin A B i ^ e i).coeff (∑ i ∈ s, e i • Finsupp.single i 1)
              else 0 := by
        intro ν hν
        rw [MvPolynomial.coeff_mul_monomial']
        have hνle : ν ≤ ∑ i ∈ s, e i • Finsupp.single i 1 := support_prod_lin_le A B s e ν hν
        have hνj : ν j = 0 := by
          have h := hνle j
          rw [sum_smul_single_apply_notMem e s hj] at h
          exact Nat.le_zero.mp h
        have hνE : ν ≤ Finsupp.single j (e j) + ∑ i ∈ s, e i • Finsupp.single i 1 := by
          have hle' : (∑ i ∈ s, e i • Finsupp.single i 1)
              ≤ Finsupp.single j (e j) + ∑ i ∈ s, e i • Finsupp.single i 1 := by
            rw [Finsupp.le_iff]
            intro i _
            rw [Finsupp.add_apply]
            exact Nat.le_add_left _ _
          exact hνle.trans hle'
        rw [if_pos hνE, add_tsub_assoc_of_le hνle]
        by_cases hEq : ν = ∑ i ∈ s, e i • Finsupp.single i 1
        · rw [if_pos hEq, hEq, tsub_self, add_zero, lin_pow_coeff_self]
        · rw [if_neg hEq]
          have hδ : (∑ i ∈ s, e i • Finsupp.single i 1) - ν ≠ 0 := by
            intro h0
            apply hEq
            exact le_antisymm hνle (tsub_eq_zero_iff_le.mp h0)
          obtain ⟨i₀, hi₀⟩ :
              ∃ i, (((∑ i ∈ s, e i • Finsupp.single i 1) - ν : ι →₀ ℕ)) i ≠ 0 := by
            by_contra h
            apply hδ
            ext i
            push_neg at h
            exact h i
          have hi₀j : i₀ ≠ j := by
            intro h
            subst i₀
            exact hi₀ (by rw [Finsupp.tsub_apply, sum_smul_single_apply_notMem e s hj, hνj,
              Nat.sub_zero])
          have hdeg0 : (lin A B j ^ e j).degreeOf i₀ = 0 := by
            refine le_antisymm ?_ (Nat.zero_le _)
            refine (MvPolynomial.degreeOf_pow_le i₀ _ (e j)).trans ?_
            rw [degreeOf_lin_of_ne A B hi₀j, mul_zero]
          have hnotmem : (Finsupp.single j (e j) + ((∑ i ∈ s, e i • Finsupp.single i 1) - ν))
              ∉ (lin A B j ^ e j).support := by
            refine MvPolynomial.notMem_support_of_degreeOf_lt (p := lin A B j ^ e j) i₀ ?_
            rw [hdeg0, Finsupp.add_apply, Finsupp.single_eq_of_ne hi₀j, zero_add]
            exact Nat.pos_of_ne_zero hi₀
          rw [MvPolynomial.notMem_support_iff.mp hnotmem, zero_mul]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : (∑ i ∈ s, e i • Finsupp.single i 1) ∈
          (∏ i ∈ s, lin A B i ^ e i).support
      · rw [Finset.sum_eq_single (∑ i ∈ s, e i • Finsupp.single i 1)]
        · rw [if_pos rfl, ih e, Finset.prod_insert hj]
        · intro ν hν hne
          rw [if_neg hne]
        · intro hnot
          exact absurd hmem hnot
      · have hcoeff : (∏ i ∈ s, lin A B i ^ e i).coeff
            (∑ i ∈ s, e i • Finsupp.single i 1) = 0 :=
          MvPolynomial.notMem_support_iff.mp hmem
        rw [Finset.sum_eq_zero fun ν hν => by
          rw [if_neg (show ¬ (ν = ∑ i ∈ s, e i • Finsupp.single i 1) from
            fun h => hmem (h ▸ hν))]]
        rw [Finset.prod_insert hj, ← ih e, hcoeff, mul_zero]

/-- **乘积最高系数**：在指数和同次数的单项式处，乘积的系数仅在指数向量等于
`Σ e_i·e_i` 时为 `∏A_i^{e_i}`。 -/
theorem prod_lin_coeff_of_degree_eq [DecidableEq ι] (A B : ι → U) :
    ∀ (s : Finset ι) (e : ι → ℕ) (l : ι →₀ ℕ),
      l.degree = ∑ i ∈ s, e i →
      (∏ i ∈ s, lin A B i ^ e i).coeff l
        = if l = ∑ i ∈ s, e i • Finsupp.single i 1 then ∏ i ∈ s, A i ^ e i else 0 := by
  intro s e l hdeg
  by_cases hEq : l = ∑ i ∈ s, e i • Finsupp.single i 1
  · rw [if_pos hEq, hEq, prod_lin_coeff_self]
  · rw [if_neg hEq]
    by_contra hne
    have hmem : l ∈ (∏ i ∈ s, lin A B i ^ e i).support := MvPolynomial.mem_support_iff.mpr hne
    have hle : l ≤ ∑ i ∈ s, e i • Finsupp.single i 1 := support_prod_lin_le A B s e l hmem
    have hdegE : (∑ i ∈ s, e i • Finsupp.single i 1).degree = ∑ i ∈ s, e i :=
      degree_sum_smul_single e
    exact hEq (eq_of_le_of_degree_eq hle (by rw [hdeg, hdegE]))

/-! ## `twist` 在单项式与最高次处的系数 -/

/-- 单点求值形式：`(Σ e_i·e_i) j = Σ i, if i = j then e i else 0`。 -/
theorem sum_smul_single_apply [DecidableEq ι] (e : ι → ℕ) (s : Finset ι) (j : ι) :
    (∑ i ∈ s, e i • Finsupp.single i 1) j = ∑ i ∈ s, if i = j then e i else 0 := by
  classical
  have hterm : ∀ i, (e i • Finsupp.single i 1) j = if i = j then e i else 0 := by
    intro i
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases hij : i = j
    · rw [if_pos hij, hij, Finsupp.single_eq_same]
    · rw [if_neg hij, Finsupp.single_eq_of_ne (Ne.symm hij)]
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih, hterm a]

/-- 指数和的规范表示：`Σ i ∈ μ.support, μ i · e_i = μ`。 -/
theorem sum_smul_single_eq_self [DecidableEq ι] (μ : ι →₀ ℕ) :
    (∑ i ∈ μ.support, μ i • Finsupp.single i 1) = μ := by
  classical
  ext j
  rw [sum_smul_single_apply, Finset.sum_ite_eq']
  by_cases hj : j ∈ μ.support
  · rw [if_pos hj]
  · rw [if_neg hj, Finsupp.notMem_support_iff.mp hj]

/-- 单项式的扭转：`twist(monomial μ d) = C(σ d) · ∏ (A_iX_i+B_i)^{μ_i}`。 -/
theorem coeff_twist_monomial (σ : U ≃+* U) (A B : ι → U) (μ : ι →₀ ℕ) (d : U) :
    twist σ A B (MvPolynomial.monomial μ d)
      = MvPolynomial.C (σ d) * μ.prod (fun i e => lin A B i ^ e) := by
  rw [twist, map_monomial, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  rfl

/-- `∏ (A_iX_i+B_i)^{μ_i}` 的总次数 ≤ `μ` 的次数。 -/
theorem totalDegree_prod_lin_le [DecidableEq ι] (A B : ι → U) (μ : ι →₀ ℕ) :
    (μ.prod (fun i e => lin A B i ^ e)).totalDegree ≤ μ.degree := by
  change (∏ i ∈ μ.support, lin A B i ^ μ i).totalDegree ≤ μ.degree
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [Finsupp.degree_apply]
  exact Finset.sum_le_sum fun i _ => totalDegree_lin_pow_le A B i (μ i)

/-- **最高次系数公式**：若 `l` 的次数不小于 `P` 的所有指数次数，则
`[X^l] P^σ(AX+B) = σ(P.coeff l)·∏A_i^{l_i}`。 -/
theorem coeff_twist_of_degree_le [DecidableEq ι] (σ : U ≃+* U) (A B : ι → U)
    (P : MvPolynomial ι U) {l : ι →₀ ℕ}
    (hle : ∀ m ∈ P.support, m.degree ≤ l.degree) :
    (twist σ A B P).coeff l = σ (P.coeff l) * ∏ i ∈ l.support, A i ^ (l i) := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [twist_finset_sum, MvPolynomial.coeff_sum]
  trans ∑ μ ∈ P.support,
      σ (P.coeff μ) * (if μ = l then ∏ i ∈ l.support, A i ^ (l i) else 0)
  · refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [coeff_twist_monomial, MvPolynomial.coeff_C_mul]
    congr 1
    by_cases hdeg : μ.degree = l.degree
    · change (∏ i ∈ μ.support, lin A B i ^ μ i).coeff l
        = if μ = l then ∏ i ∈ l.support, A i ^ l i else 0
      rw [prod_lin_coeff_of_degree_eq A B μ.support μ l (by
        rw [← Finsupp.degree_apply]
        exact hdeg.symm)]
      rw [sum_smul_single_eq_self]
      by_cases hEq : μ = l
      · rw [if_pos hEq, if_pos hEq.symm]
        rw [hEq]
      · rw [if_neg hEq, if_neg (fun h => hEq h.symm)]
    · have hlt : μ.degree < l.degree := lt_of_le_of_ne (hle μ hμ) hdeg
      have hzero : (μ.prod (fun i e => lin A B i ^ e)).coeff l = 0 := by
        refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt ?_
        rw [← Finsupp.degree_apply]
        exact lt_of_le_of_lt (totalDegree_prod_lin_le A B μ) hlt
      rw [hzero, if_neg (fun h => hdeg (by rw [h]))]
  · rw [Finset.sum_eq_single l]
    · rw [if_pos rfl]
    · intro μ _ hne
      rw [if_neg hne, mul_zero]
    · intro hnot
      rw [if_pos rfl, MvPolynomial.notMem_support_iff.mp hnot, map_zero, zero_mul]

/-- **`p` 次幂的系数**：`[X^{p·μ}] F^p = ([X^μ] F)^p`。 -/
theorem coeff_pow_smul {p : ℕ} [CharP U p] [PerfectField U] [Fact p.Prime]
    (F : MvPolynomial ι U) (μ : ι →₀ ℕ) :
    (F ^ p).coeff (p • μ) = (F.coeff μ) ^ p := by
  rw [← expand_map_frobenius F, MvPolynomial.coeff_expand_smul _ (Fact.out : p.Prime).ne_zero,
    MvPolynomial.coeff_map, frobenius_def]

end Kubota
end FormalDerivativeSchanuel

