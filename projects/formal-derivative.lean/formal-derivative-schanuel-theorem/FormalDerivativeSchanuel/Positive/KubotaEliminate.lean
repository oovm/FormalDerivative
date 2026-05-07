import FormalDerivativeSchanuel.Positive.KubotaProp12

/-!
# Kubota–Pellarin 命题 1.2：特征向量层的线性系数比较

从特征向量方程 `G^σ(AX+B) = Q·G`（`G = Σ c_i X_i + B^p`）比较 `X_i` 处的系数，
得 `σ(c_i)·A_i = Q·c_i`。所用工具：
* `twist_linear`：线性部分的扭转是逐项的；
* `coeff_lin_single`：线性因子在 `e_i` 处的系数为 `A_i`；
* `coeff_pow_single_one`：`p` 次幂在 `e_i` 处（指数不可被 `p` 整除）的系数为零。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Kubota

open MvPolynomial

variable {U : Type*} [Field U]
variable {ι : Type*}

/-! ## 线性因子的单点系数 -/

/-- `[X_i] lin_i = A_i`。 -/
theorem coeff_lin_single [DecidableEq ι] (A B : ι → U) (j : ι) :
    (lin A B j).coeff (Finsupp.single j 1) = A j := by
  show (MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)).coeff
    (Finsupp.single j 1) = A j
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl,
    mul_one, MvPolynomial.coeff_C,
    if_neg (by
      intro h
      have h1 : (Finsupp.single j 1) j = (0 : ι →₀ ℕ) j :=
        congrArg (fun x : ι →₀ ℕ => x j) h.symm
      simp at h1),
    add_zero]

/-- `i ≠ j` 时 `[X_i] lin_j = 0`。 -/
theorem coeff_lin_single_of_ne [DecidableEq ι] (A B : ι → U) {i j : ι} (h : i ≠ j) :
    (lin A B j).coeff (Finsupp.single i 1) = 0 := by
  show (MvPolynomial.C (A j) * MvPolynomial.X j + MvPolynomial.C (B j)).coeff
    (Finsupp.single i 1) = 0
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
    if_neg (by
      intro hEq
      rcases (Finsupp.single_eq_single_iff j i 1 1).mp hEq with ⟨hji, _⟩ | ⟨h1, _⟩
      · exact h hji.symm
      · exact absurd h1 one_ne_zero),
    mul_zero, MvPolynomial.coeff_C,
    if_neg (by
      intro hEq
      have h1 : (Finsupp.single i 1) i = (0 : ι →₀ ℕ) i :=
        congrArg (fun x : ι →₀ ℕ => x i) hEq.symm
      simp at h1),
    add_zero]

/-! ## 线性部分的扭转 -/

theorem twist_linear [Fintype ι] (σ : U ≃+* U) (A B : ι → U) (c : ι → U) :
    twist σ A B (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i)
      = ∑ i, MvPolynomial.C (σ (c i)) * lin A B i := by
  rw [twist_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twist_mul, twist_C, twist_X_eq_lin]

/-- 特征向量方程在 `X_i` 处的系数。 -/
theorem coeff_twist_linear_eq [Fintype ι] [DecidableEq ι] (σ : U ≃+* U) (A B : ι → U)
    (c : ι → U) (i : ι) :
    (twist σ A B (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j)).coeff (Finsupp.single i 1)
      = σ (c i) * A i := by
  rw [twist_linear, MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · rw [MvPolynomial.coeff_C_mul, coeff_lin_single]
  · intro j _ hji
    rw [MvPolynomial.coeff_C_mul, coeff_lin_single_of_ne A B (Ne.symm hji), mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-! ## `p` 次幂的支撑消失 -/

theorem coeff_expand_eq_zero_of_not_dvd [DecidableEq ι] (p : ℕ) (Q : MvPolynomial ι U)
    {m : ι →₀ ℕ} (hm : ∀ ν : ι →₀ ℕ, p • ν ≠ m) :
    (MvPolynomial.expand p Q).coeff m = 0 := by
  conv_lhs => rw [MvPolynomial.as_sum Q]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun ν _ => ?_
  rw [MvPolynomial.expand_monomial, MvPolynomial.coeff_monomial]
  exact if_neg (hm ν)

theorem coeff_pow_eq_zero_of_not_dvd {p : ℕ} [CharP U p] [Fact p.Prime] [DecidableEq ι]
    (F : MvPolynomial ι U) {m : ι →₀ ℕ} (hm : ∀ ν : ι →₀ ℕ, p • ν ≠ m) :
    (F ^ p).coeff m = 0 := by
  rw [← expand_map_frobenius F]
  exact coeff_expand_eq_zero_of_not_dvd p _ hm

/-- `p ≥ 2` 时，`p` 次幂在 `e_i` 处的系数为零。 -/
theorem coeff_pow_single_one [CharP U p] [PerfectField U] [Fact p.Prime] [DecidableEq ι]
    (F : MvPolynomial ι U) (i : ι) (hp : 2 ≤ p) :
    (F ^ p).coeff (Finsupp.single i 1) = 0 := by
  refine coeff_pow_eq_zero_of_not_dvd F fun ν h => ?_
  have h1 : (p • ν) i = (Finsupp.single i 1) i := by rw [h]
  rw [Finsupp.smul_apply, Finsupp.single_eq_same] at h1
  have hdvd : p ∣ 1 := ⟨ν i, h1.symm⟩
  have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-! ## 线性系数方程 -/

/-- **线性系数方程**：特征向量方程 `G^σ(AX+B) = Q·G`（`G = Σc_iX_i + B^p`）蕴含
`σ(c_i)·A_i = Q·c_i`。 -/
theorem coeff_eigen_linear [CharP U p] [PerfectField U] [Fact p.Prime]
    [Fintype ι] [DecidableEq ι] (σ : U ≃+* U) (A B : ι → U) {c : ι → U}
    {b : MvPolynomial ι U} {Q : U}
    (hG : twist σ A B ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) + b ^ p)
      = MvPolynomial.C Q * ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) + b ^ p))
    (i : ι) : σ (c i) * A i = Q * c i := by
  have h := congrArg (fun P : MvPolynomial ι U => P.coeff (Finsupp.single i 1)) hG
  rw [twist_add, twist_pow, MvPolynomial.coeff_add, coeff_twist_linear_eq,
    coeff_pow_single_one (twist σ A B b) i (Fact.out : p.Prime).two_le, add_zero,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add] at h
  have hLc : (∑ j, MvPolynomial.C (c j) * MvPolynomial.X j).coeff (Finsupp.single i 1)
      = c i := by
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, if_pos rfl, mul_one]
    · intro j _ hji
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        if_neg (by
          intro hEq
          rcases (Finsupp.single_eq_single_iff j i 1 1).mp hEq with ⟨hji', _⟩ | ⟨h1, _⟩
          · exact hji hji'
          · exact absurd h1 one_ne_zero),
        mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hLc, coeff_pow_single_one b i (Fact.out : p.Prime).two_le, add_zero] at h
  exact h

/-! ## 最高单项式与线性部分的高次消失 -/

theorem totalDegree_C_mul_X_le (f : ι → U) (i : ι) :
    (MvPolynomial.C (f i) * MvPolynomial.X i).totalDegree ≤ 1 := by
  rw [MvPolynomial.C_mul_X_eq_monomial]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  simp

/-- 线性组合 `Σ C(f i)·lin_i` 在次数 ≥ 2 的单项式处系数为零。 -/
theorem coeff_sum_C_mul_lin_eq_zero [Fintype ι] (A B : ι → U) (f : ι → U) {m : ι →₀ ℕ}
    (hm : 2 ≤ m.degree) :
    (∑ i, MvPolynomial.C (f i) * lin A B i).coeff m = 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (f := lin A B i) (d := m) ?_, mul_zero]
  rw [← Finsupp.degree_apply]
  exact lt_of_le_of_lt (totalDegree_lin_le A B i) (by omega)

/-- 线性组合 `Σ C(f i)·X_i` 在次数 ≥ 2 的单项式处系数为零。 -/
theorem coeff_sum_C_mul_X_eq_zero [Fintype ι] (f : ι → U) {m : ι →₀ ℕ}
    (hm : 2 ≤ m.degree) :
    (∑ i, MvPolynomial.C (f i) * MvPolynomial.X i).coeff m = 0 := by
  classical
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_eq_zero_of_totalDegree_lt (f := MvPolynomial.X i) (d := m) ?_, mul_zero]
  rw [← Finsupp.degree_apply, MvPolynomial.totalDegree_X]
  omega

theorem degree_smul (p : ℕ) (m : ι →₀ ℕ) : (p • m).degree = p * m.degree := by
  rw [map_nsmul]
  rfl

/-- 非常数多项式有最高次单项式（次数最大且非零）。 -/
theorem exists_top_monomial_of_ne_const (b : MvPolynomial ι U)
    (hb : ∃ m ∈ b.support, m ≠ 0) :
    ∃ l ∈ b.support, l ≠ 0 ∧ ∀ m ∈ b.support, m.degree ≤ l.degree := by
  classical
  obtain ⟨m₀, hm₀, hmne₀⟩ := hb
  obtain ⟨l, hlmem, hlmax⟩ := Finset.exists_max_image b.support
    (fun m => Finsupp.degree m) ⟨m₀, hm₀⟩
  refine ⟨l, hlmem, ?_, hlmax⟩
  intro h0
  have hmd : 0 < m₀.degree := by
    rcases Nat.eq_zero_or_pos m₀.degree with h | h
    · exact absurd ((Finsupp.degree_eq_zero_iff m₀).mp h) hmne₀
    · exact h
  have := hlmax m₀ hm₀
  rw [h0] at this
  simp only [map_zero] at this
  omega

/-! ## 消元步：`B ∈ U` -/

/-- **命题 1.2 的消元步**：若 `Σc_iX_i + B^p` 是特征向量（特征值 `Q`）且某 `c_i ≠ 0`，
则在「无特征向量」假设下 `B` 必为常数。 -/
theorem pow_part_mem_C [CharP U p] [PerfectField U] [Fact p.Prime]
    [Fintype ι] [DecidableEq ι] (σ : U ≃+* U) (A B : ι → U) (hA : ∀ i, A i ≠ 0)
    {c : ι → U} {b : MvPolynomial ι U} {Q : U}
    (hG : twist σ A B ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) + b ^ p)
      = MvPolynomial.C Q * ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) + b ^ p))
    (hnoeig : ∀ (i : ι) (m : ι →₀ ℕ), m ≠ 0 →
      ∀ x : U, σ x = ((∏ j ∈ m.support, A j ^ (m j)) ^ p / A i) * x → x = 0)
    (hsome : ∃ i, c i ≠ 0) : ∃ c0 : U, b = MvPolynomial.C c0 := by
  classical
  by_contra hbconst
  have hb : ∃ m ∈ b.support, m ≠ 0 := by
    by_contra h
    push_neg at h
    apply hbconst
    refine ⟨b.coeff 0, ?_⟩
    ext m
    rw [MvPolynomial.coeff_C]
    by_cases hm : m = 0
    · simp [hm]
    · rw [if_neg (fun h0 => hm h0.symm)]
      by_contra hcoeff
      exact hm (h m (MvPolynomial.mem_support_iff.mpr hcoeff))
  obtain ⟨l, hlmem, hlne, hlmax⟩ := exists_top_monomial_of_ne_const b hb
  have hPne : (∏ j ∈ l.support, A j ^ (l j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hA j)
  have hbb : b.coeff l ≠ 0 := MvPolynomial.mem_support_iff.mp hlmem
  have hci : ∀ i, σ (c i) * A i = Q * c i := fun i => coeff_eigen_linear σ A B hG i
  have hQne : Q ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome
    intro hQ
    apply hi
    have h := hci i
    rw [hQ, zero_mul] at h
    exact σ.injective (by simpa only [map_zero] using (mul_eq_zero.mp h).resolve_right (hA i))
  have hdeg2 : 2 ≤ (p • l).degree := by
    rw [degree_smul]
    have hl1 : 1 ≤ l.degree := by
      rcases Nat.eq_zero_or_pos l.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff l).mp h) hlne
      · exact h
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 = 2 * 1 := (mul_one 2).symm
      _ ≤ p * l.degree := Nat.mul_le_mul hp2 hl1
  have hLHS : (twist σ A B ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) + b ^ p)).coeff
        (p • l) = (σ (b.coeff l)) ^ p * (∏ j ∈ l.support, A j ^ (l j)) ^ p := by
    rw [twist_add, twist_pow, twist_linear, MvPolynomial.coeff_add,
      coeff_sum_C_mul_lin_eq_zero A B (fun i => σ (c i)) hdeg2, zero_add,
      coeff_pow_smul, coeff_twist_of_degree_le σ A B b hlmax, mul_pow]
  have hRHS : (MvPolynomial.C Q * ((∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) + b ^ p)).coeff
        (p • l) = Q * (b.coeff l) ^ p := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add,
      coeff_sum_C_mul_X_eq_zero c hdeg2, zero_add, coeff_pow_smul]
  have hkey : (σ (b.coeff l)) ^ p * (∏ j ∈ l.support, A j ^ (l j)) ^ p
      = Q * (b.coeff l) ^ p := by
    have h := congrArg (fun P : MvPolynomial ι U => P.coeff (p • l)) hG
    rw [hLHS, hRHS] at h
    exact h
  have hall : ∀ i, c i = 0 := by
    intro i
    have hr : σ (c i / (b.coeff l) ^ p)
        = ((∏ j ∈ l.support, A j ^ (l j)) ^ p / A i) * (c i / (b.coeff l) ^ p) := by
      have hPpow : (∏ j ∈ l.support, A j ^ (l j)) ^ p ≠ 0 := pow_ne_zero _ hPne
      have hσbb : (σ (b.coeff l)) ^ p
          = Q * (b.coeff l) ^ p / (∏ j ∈ l.support, A j ^ (l j)) ^ p := by
        rw [eq_div_iff hPpow]
        exact hkey
      have h1 : σ (c i / (b.coeff l) ^ p) = σ (c i) / (σ (b.coeff l)) ^ p := by
        rw [map_div₀, map_pow]
      rw [h1, (eq_div_iff (hA i)).mpr (hci i), hσbb]
      field_simp [hQne, hA i, hbb, hPne] <;> ring
    have hz := hnoeig i l hlne (c i / (b.coeff l) ^ p) hr
    rcases div_eq_zero_iff.mp hz with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ hbb)
  obtain ⟨i, hi⟩ := hsome
  exact hi (hall i)

end Kubota
end FormalDerivativeSchanuel
