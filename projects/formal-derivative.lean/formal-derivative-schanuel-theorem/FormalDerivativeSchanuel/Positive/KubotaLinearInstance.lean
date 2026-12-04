import FormalDerivativeSchanuel.Positive.KubotaNormalize

/-!
# 线性 Kubota 特征向量的实际函数方程接口

`fixed_relation_of_common_weight` 从非常数特征多项式推出固定系数关系。
本文件提供反方向的接线：若已知
`A*u = σ(u) + Σ i, d i * B i` 且 `σ(d i)=d i`，则
`P = Σ i, C(d i)*X i + C(u)` 满足同一个扭转特征方程。
Pellarin 插值函数的仿射差分方程正是这种形状。
-/

namespace FormalDerivativeSchanuel
namespace Kubota

open MvPolynomial

variable {U ι : Type*} [Field U] [Fintype ι] [DecidableEq ι]

/-- 由实际非齐次差分方程构造线性特征向量。 -/
theorem isEigenWith_linear_of_relation
    (σ : U ≃+* U) (a u : U) (B d : ι → U)
    (hd : ∀ i, σ (d i) = d i)
    (hu : a * u = σ u + ∑ i, d i * B i) :
    IsEigenWith σ (fun _ => a) B a
      ((∑ i, C (d i) * X i) + C u) := by
  unfold IsEigenWith
  rw [twist_add, twist_finset_sum]
  simp_rw [twist_mul, twist_C, twist_X]
  have hterm (i : ι) :
      C (σ (d i)) * (C a * X i + C (B i))
        = C a * (C (d i) * X i) + C (d i * B i) := by
    rw [hd i, map_mul]
    ring
  have hsum : ∑ i, C (σ (d i)) * (C a * X i + C (B i))
      = C a * (∑ i, C (d i) * X i) + C (∑ i, d i * B i) := by
    calc
      ∑ i, C (σ (d i)) * (C a * X i + C (B i))
          = ∑ i, (C a * (C (d i) * X i) + C (d i * B i)) :=
            Finset.sum_congr rfl fun i _ => hterm i
      _ = (∑ i, C a * (C (d i) * X i)) + ∑ i, C (d i * B i) :=
            Finset.sum_add_distrib
      _ = C a * (∑ i, C (d i) * X i) + C (∑ i, d i * B i) := by
            rw [Finset.mul_sum, map_sum]
  rw [hsum, mul_add, ← map_mul C a u, hu, map_add, map_sum]
  ring

/-- 线性多项式在 `X_j` 处的系数就是 `d j`。 -/
theorem coeff_linear_add_C (d : ι → U) (u : U) (j : ι) :
    ((∑ i, C (d i) * X i) + C u).coeff (Finsupp.single j 1) = d j := by
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
  have hC : (C u : MvPolynomial ι U).coeff (Finsupp.single j 1) = 0 := by
    rw [coeff_C]
    have hne : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 := by
      intro h
      have := congrArg (fun m : ι →₀ ℕ => m j) h
      simp at this
    rw [if_neg hne]
  rw [hC, add_zero]
  rw [Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro i _ hij
    have hne : Finsupp.single i 1 ≠ Finsupp.single j 1 := by
      intro h
      rcases (Finsupp.single_eq_single_iff i j 1 1).mp h with ⟨hij', _⟩ | ⟨h1, _⟩
      · exact hij hij'
      · exact absurd h1 one_ne_zero
    simp [coeff_C_mul, coeff_X, hne]
  · intro hj'
    exact absurd (Finset.mem_univ j) hj'

/-- 只要某个线性系数非零，线性多项式就不是常数多项式。 -/
theorem linear_add_C_ne_C_of_exists_ne_zero
    (d : ι → U) (u : U) (j : ι) (hj : d j ≠ 0) :
    ∀ c : U, (∑ i, C (d i) * X i) + C u ≠ C c := by
  intro c hc
  have hcoeff := congrArg (fun P : MvPolynomial ι U => P.coeff (Finsupp.single j 1)) hc
  rw [coeff_linear_add_C d u j, coeff_C] at hcoeff
  have hne : (0 : ι →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro h
    have := congrArg (fun m : ι →₀ ℕ => m j) h
    simp at this
  rw [if_neg hne] at hcoeff
  exact hj hcoeff

/-- 给定实际仿射差分方程与正幂非共振条件，Kubota 归一化返回固定系数关系。 -/
theorem fixed_relation_of_linear_difference
    {p : ℕ} [CharP U p] [PerfectField U] [Fact p.Prime]
    (σ : U ≃+* U) (a u : U) (ha : a ≠ 0) (B d : ι → U)
    (hd : ∀ i, σ (d i) = d i)
    (hu : a * u = σ u + ∑ i, d i * B i)
    (hpos : ∀ (n : ℕ), n ≠ 0 → ∀ x : U, σ x = a ^ n * x → x = 0)
    (j : ι) (hj : d j ≠ 0) :
    ∃ (j' : ι) (d' : ι → U) (u' : U),
      d' j' = 1 ∧ (∀ i, σ (d' i) = d' i) ∧
      u' = σ u' / a + (∑ i, d' i * B i) / a := by
  let P : MvPolynomial ι U := (∑ i, C (d i) * X i) + C u
  have he : IsEigenWith σ (fun _ => a) B a P :=
    isEigenWith_linear_of_relation σ a u B d hd hu
  exact fixed_relation_of_common_weight σ a ha B hpos P
    (linear_add_C_ne_C_of_exists_ne_zero d u j hj) a he

end Kubota
end FormalDerivativeSchanuel
