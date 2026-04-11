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

end Kubota
end FormalDerivativeSchanuel
