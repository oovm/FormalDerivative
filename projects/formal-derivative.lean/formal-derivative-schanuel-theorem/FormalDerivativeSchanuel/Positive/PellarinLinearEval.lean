import FormalDerivativeSchanuel.Positive.PellarinResidueLinear

/-!
# 固定系数 Pellarin 插值组合在 `t=θ` 的求值

第 `i` 个插值项对 `β` 的依赖是 `β^(q^i)`。在特征 `p` 中，Frobenius 的有限和与
`F_q` 标量乘法保持这一形式，因此固定 `d_i∈F_q` 的线性组合在 `t=θ` 处就是
`Σ d_i log_C β_i`。本文件只处理可和插值级数的代数重排。
-/

set_option linter.unusedSectionVars false

namespace FormalDerivativeSchanuel
namespace Positive
namespace PellarinLinearEval

open Finset
open OmegaGen

variable (F : Type*) [Field F] [Fintype F]
variable (p f : ℕ) [Fact (Nat.Prime p)] [CharP F p]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 有限域标量的 `q^i` 次幂不变。 -/
theorem coeff_pow_card_pow (d : F) (i : ℕ) : d ^ (Fintype.card F ^ i) = d := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

/-- 插值项对 `β` 的有限和保持加性。 -/
theorem interpolationTermAt_sum (hcard : Fintype.card F = p ^ f)
    (t : LaurentSeries F) {κ : Type*} (s : Finset κ) (β : κ → LaurentSeries F) (i : ℕ) :
    interpolationTermAt F t (∑ j ∈ s, β j) i =
      ∑ j ∈ s, interpolationTermAt F t (β j) i := by
  change (-1 : LaurentSeries F) ^ i * (∑ j ∈ s, β j) ^ (Fintype.card F ^ i) *
      (interpolationDenomAt F t i)⁻¹ =
    ∑ j ∈ s, (-1 : LaurentSeries F) ^ i * β j ^ (Fintype.card F ^ i) *
      (interpolationDenomAt F t i)⁻¹
  have hpow : (∑ j ∈ s, β j) ^ (Fintype.card F ^ i) =
      ∑ j ∈ s, β j ^ (Fintype.card F ^ i) := by
    have hchar : Fintype.card F ^ i = p ^ (f * i) := by rw [hcard, pow_mul]
    rw [hchar, sum_pow_char_pow]
  rw [hpow, Finset.mul_sum, Finset.sum_mul]

/-- `F_q` 标量可从插值项中提出。 -/
theorem interpolationTermAt_mul_coeff
    (t : LaurentSeries F) (d : F) (β : LaurentSeries F) (i : ℕ) :
    interpolationTermAt F t ((algebraMap F (LaurentSeries F) d) * β) i =
      (algebraMap F (LaurentSeries F) d) * interpolationTermAt F t β i := by
  change (-1 : LaurentSeries F) ^ i *
      ((algebraMap F (LaurentSeries F) d) * β) ^ (Fintype.card F ^ i) *
      (interpolationDenomAt F t i)⁻¹ =
    (algebraMap F (LaurentSeries F) d) *
      ((-1 : LaurentSeries F) ^ i * β ^ (Fintype.card F ^ i) *
        (interpolationDenomAt F t i)⁻¹)
  rw [mul_pow, show (algebraMap F (LaurentSeries F) d) ^ Fintype.card F ^ i =
      algebraMap F (LaurentSeries F) d from by
    rw [← map_pow, coeff_pow_card_pow]]
  ring

/-- 固定系数的有限和在每个插值指标上可逐项展开。 -/
theorem sum_d_interpolationTermAt (hcard : Fintype.card F = p ^ f)
    (t : LaurentSeries F) (d : ι → F) (β : ι → LaurentSeries F) (i : ℕ) :
    ∑ j, algebraMap F (LaurentSeries F) (d j) * interpolationTermAt F t (β j) i =
      interpolationTermAt F t (∑ j, algebraMap F (LaurentSeries F) (d j) * β j) i := by
  rw [interpolationTermAt_sum F p f hcard t Finset.univ
    (fun j => algebraMap F (LaurentSeries F) (d j) * β j) i]
  apply Finset.sum_congr rfl
  intro j _
  rw [interpolationTermAt_mul_coeff]

/-- **固定系数组合在 `t=θ` 的值**。 -/
theorem pellarinLAt_sum_mul_coeff (hcard : Fintype.card F = p ^ f)
    (d : ι → F) (β : ι → LaurentSeries F)
    (hsum : ∀ j, Summable (interpolationTermAt F (thetaG F) (β j))) :
    pellarinLAt F (thetaG F) (∑ j, algebraMap F (LaurentSeries F) (d j) * β j) =
      ∑ j, algebraMap F (LaurentSeries F) (d j) * pellarinLAt F (thetaG F) (β j) := by
  have hsumd (j : ι) : Summable (interpolationTermAt F (thetaG F)
      (algebraMap F (LaurentSeries F) (d j) * β j)) := by
    have heq : (fun i => interpolationTermAt F (thetaG F)
        (algebraMap F (LaurentSeries F) (d j) * β j) i) =
        fun i => algebraMap F (LaurentSeries F) (d j) *
          interpolationTermAt F (thetaG F) (β j) i := by
      funext i
      exact interpolationTermAt_mul_coeff F (thetaG F) (d j) (β j) i
    rw [show interpolationTermAt F (thetaG F)
        (algebraMap F (LaurentSeries F) (d j) * β j) =
      fun i => algebraMap F (LaurentSeries F) (d j) *
        interpolationTermAt F (thetaG F) (β j) i from funext (fun i =>
          interpolationTermAt_mul_coeff F (thetaG F) (d j) (β j) i)]
    exact (hsum j).mul_left _
  unfold pellarinLAt
  have hswap : ∑' i, interpolationTermAt F (thetaG F)
      (∑ j, algebraMap F (LaurentSeries F) (d j) * β j) i =
      ∑ j, ∑' i, algebraMap F (LaurentSeries F) (d j) *
        interpolationTermAt F (thetaG F) (β j) i := by
    have hcomm : ∑' i, ∑ j, algebraMap F (LaurentSeries F) (d j) *
          interpolationTermAt F (thetaG F) (β j) i =
        ∑ j, ∑' i, algebraMap F (LaurentSeries F) (d j) *
          interpolationTermAt F (thetaG F) (β j) i :=
      Summable.tsum_finsetSum (s := Finset.univ)
        (fun j _ => (hsum j).mul_left _)
    rw [← hcomm]
    apply tsum_congr
    intro i
    exact (sum_d_interpolationTermAt F p f hcard (thetaG F) d β i).symm
  rw [hswap]
  apply Finset.sum_congr rfl
  intro j _
  rw [tsum_mul_left]

/-- 若组合后的插值级数可和，则其在 `θ` 的值是对应的 Carlitz 对数线性组合。 -/
theorem pellarinLAt_theta_sum_mul_coeff (hcard : Fintype.card F = p ^ f)
    (d : ι → F) (β : ι → LaurentSeries F)
    (hsum : ∀ j, Summable (interpolationTermAt F (thetaG F) (β j))) :
    pellarinLAt F (thetaG F) (∑ j, algebraMap F (LaurentSeries F) (d j) * β j) =
      ∑ j, algebraMap F (LaurentSeries F) (d j) * logCarlitzEval F (β j) := by
  rw [pellarinLAt_sum_mul_coeff F p f hcard d β hsum]
  apply Finset.sum_congr rfl
  intro j _
  rw [pellarinLAt_theta F (β j)]

/-- 二元实例的 `u,w` 输入均满足插值可和性。 -/
theorem summable_interpolationTermAt_u_or_w (j : Fin 2) :
    Summable (interpolationTermAt F (thetaG F) (![uG F, wG (F := F)] j)) := by
  fin_cases j
  · exact summable_interpolationTermAt_uG F
  · exact summable_interpolationTermAt_wG F

/-- 二元实例的固定 `F_q` 系数组合在 `θ` 处的对数求值。 -/
theorem pellarinLAt_theta_binary (hcard : Fintype.card F = p ^ f)
    (d : Fin 2 → F) :
    pellarinLAt F (thetaG F)
        (∑ j, algebraMap F (LaurentSeries F) (d j) * ![uG F, wG (F := F)] j) =
      algebraMap F (LaurentSeries F) (d 0) * lamG₁ F +
        algebraMap F (LaurentSeries F) (d 1) * lamG₂ F := by
  rw [pellarinLAt_theta_sum_mul_coeff F p f hcard d ![uG F, wG (F := F)]
    (summable_interpolationTermAt_u_or_w F)]
  rw [Fin.sum_univ_two]
  change algebraMap F (LaurentSeries F) (d 0) * logCarlitzEval F (uG F) +
      algebraMap F (LaurentSeries F) (d 1) * logCarlitzEval F (wG (F := F)) =
    algebraMap F (LaurentSeries F) (d 0) * lamG₁ F +
      algebraMap F (LaurentSeries F) (d 1) * lamG₂ F
  rw [show logCarlitzEval F (uG F) = lamG₁ F from rfl,
    show logCarlitzEval F (wG (F := F)) = lamG₂ F from rfl]

/-- 固定 `F_q` 系数的二元齐次对数关系只能是平凡关系。 -/
theorem binary_coeff_eq_zero_of_log_relation (hf : 1 ≤ f)
    (hcard : Fintype.card F = p ^ f) (d : Fin 2 → F)
    (h : algebraMap F (LaurentSeries F) (d 0) * lamG₁ F +
      algebraMap F (LaurentSeries F) (d 1) * lamG₂ F = 0) :
    d 0 = 0 ∧ d 1 = 0 := by
  have hmem (j : Fin 2) : algebraMap F (LaurentSeries F) (d j) ∈
      IntermediateField.adjoin F ({thetaG F} : Set (LaurentSeries F)) :=
    IntermediateField.algebraMap_mem _ _
  obtain ⟨h0, h1⟩ := carlitzBinary_linearIndependent_adjoin_G F p f hf hcard
    (algebraMap F (LaurentSeries F) (d 0)) (algebraMap F (LaurentSeries F) (d 1))
    (hmem 0) (hmem 1) h
  exact ⟨(algebraMap F (LaurentSeries F)).injective (h0.trans (map_zero _).symm),
    (algebraMap F (LaurentSeries F)).injective (h1.trans (map_zero _).symm)⟩

end PellarinLinearEval
end Positive
end FormalDerivativeSchanuel
