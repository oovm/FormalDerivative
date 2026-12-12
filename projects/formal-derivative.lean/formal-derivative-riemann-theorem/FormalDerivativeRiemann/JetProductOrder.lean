import FormalDerivativeRiemann.LocalJetOrder

/-!
# 局部整系数级数的截断求值在模 m 阶下保持乘法
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {F K} {P : Place F K} {a b : ℤ} {x y : K} {m : ℕ}

variable {z : K} {u v : PowerSeries K}

theorem orderAtLeast.one : orderAtLeast F K P 0 (1 : K) := by
  have h := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
  rw [map_one] at h
  right
  simp [h]

def JetIntegral (P : Place F K) (u : PowerSeries K) : Prop :=
  ∀ n, orderAtLeast F K P 0 (coeff n u)

theorem JetIntegral.mul (hu : JetIntegral P u) (hv : JetIntegral P v) :
    JetIntegral P (u*v) := by
  intro n
  rw [coeff_mul]
  exact orderAtLeast.sum _ _ fun a _ => ((hu a.1).mul (hv a.2)).weaken (by decide)

theorem JetIntegral.trunc (hu : JetIntegral P u) (m n : ℕ) :
    orderAtLeast F K P 0 ((PowerSeries.trunc m u).coeff n) := by
  rw [coeff_trunc]
  split
  · exact hu n
  · exact Or.inl rfl

theorem JetIntegral.value (hu : JetIntegral P u) (hz : orderAtLeast F K P 1 z) (m : ℕ) :
    orderAtLeast F K P 0 (jetValue z m u) := by
  apply orderAtLeast.sum
  exact fun j _ => ((hu j).mul (hz.pow j)).weaken (by simp)

theorem jetValue_eq_eval (z : K) (m : ℕ) (u : PowerSeries K) :
    jetValue z m u = (PowerSeries.trunc m u).eval z := by
  rw [← Polynomial.eval₂_id, eval₂_trunc_eq_sum_range]
  rfl

/-- 低于 m 的系数先精确消掉。尾部每一项各自达到 m 阶，无须累加损失。 -/
theorem jetValue_mul_order (hu : JetIntegral P u) (hv : JetIntegral P v)
    (hz : orderAtLeast F K P 1 z) (m : ℕ) :
    orderAtLeast F K P m (jetValue z m u * jetValue z m v - jetValue z m (u*v)) := by
  rw [jetValue_eq_eval, jetValue_eq_eval, jetValue_eq_eval, ← Polynomial.eval_mul,
    ← Polynomial.eval_sub, Polynomial.eval_eq_sum_range]
  apply orderAtLeast.sum
  intro j _
  rw [Polynomial.coeff_sub]
  by_cases hj : j < m
  · have hh := congrArg (fun p : K[X] => p.coeff j) (trunc_trunc_mul_trunc (n := m) u v)
    simp only [coeff_trunc, ite_eq_left hj, ← Polynomial.coe_mul, Polynomial.coeff_coe] at hh
    rw [coeff_trunc, ite_eq_left hj, hh, sub_self, zero_mul]
    exact Or.inl rfl
  · rw [coeff_trunc, ite_eq_right hj, sub_zero, Polynomial.coeff_mul]
    have h : orderAtLeast F K P 0 (∑ a ∈ antidiagonal j,
        (PowerSeries.trunc m u).coeff a.1 * (PowerSeries.trunc m v).coeff a.2) :=
      orderAtLeast.sum _ _ fun a _ =>
        ((hu.trunc m a.1).mul (hv.trunc m a.2)).weaken (by decide)
    exact (h.mul (hz.pow j)).weaken (by simp; omega)

/-- x 为该级数在 z 处的模 m 阶代表，额外记录系数和代表的局部整性。 -/
structure JetMatch (P : Place F K) (z : K) (m : ℕ) (u : PowerSeries K) (x : K) : Prop where
  series : JetIntegral P u
  value : orderAtLeast F K P 0 x
  error : orderAtLeast F K P m (x - jetValue z m u)

theorem JetMatch.mul (hu : JetMatch P z m u x) (hv : JetMatch P z m v y)
    (hz : orderAtLeast F K P 1 z) : JetMatch P z m (u*v) (x*y) := by
  refine ⟨hu.series.mul hv.series, (hu.value.mul hv.value).weaken (by decide), ?_⟩
  have h₁ := (hu.error.mul hv.value).weaken (b := (m : ℤ)) (by simp)
  have h₂ := ((hu.series.value hz m).mul hv.error).weaken (b := (m : ℤ)) (by simp)
  have h := (h₁.add h₂).add (jetValue_mul_order hu.series hv.series hz m)
  convert h using 1
  ring

theorem JetMatch.one (P : Place F K) (z : K) (hm : 0 < m) :
    JetMatch P z m 1 1 := by
  refine ⟨?_, orderAtLeast.one, Or.inl ?_⟩
  · intro n
    rw [coeff_one]
    split
    · exact orderAtLeast.one
    · exact Or.inl rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [jetValue_eq_eval, trunc_one, Polynomial.eval_one, sub_self]

theorem JetMatch.pow (hu : JetMatch P z m u x) (hz : orderAtLeast F K P 1 z)
    (hm : 0 < m) (n : ℕ) : JetMatch P z m (u^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact JetMatch.one P z hm
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hu hz

theorem jetMatch_shift (hx : orderAtLeast F K P 0 x) (hz : orderAtLeast F K P 1 z)
    (hm : 2 ≤ m) : JetMatch P z m (C x + X) (x+z) := by
  refine ⟨?_, hx.add (hz.weaken (by decide)), Or.inl ?_⟩
  · intro n
    rw [map_add, coeff_C, coeff_X]
    apply orderAtLeast.add
    · split
      · exact hx
      · exact Or.inl rfl
    · split
      · exact orderAtLeast.one
      · exact Or.inl rfl
  · rw [jetValue_eq_eval, map_add, trunc_X_of hm]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [trunc_C, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, sub_self]

end FormalDerivativeRiemann.GeneralFunctionField
