import FormalDerivativeRiemann.ResidualTaylor

/-!
# 可分代数展开的线性极点预算

用真实位置上的 L(nD) 作过滤。平移到零常数项之后，每个非线性项至少
含两个正阶因子；这节省的一份预算正好支付一次固定系数的极点。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {K}

theorem trueSection_mono {D E : Place F K →₀ ℤ} (h : D ≤ E) :
    trueRiemannRochSpace F K D ≤ trueRiemannRochSpace F K E := by
  intro x hx
  by_cases h0 : x = 0
  · subst x; exact Submodule.zero_mem _
  exact (mem_trueRiemannRochSpace_iff F K h0).mpr fun P =>
    le_trans ((mem_trueRiemannRochSpace_iff F K h0).mp hx P) (add_le_add_left (h P) _)

private theorem pole_product {D : Place F K →₀ ℤ} (hD : 0 ≤ D) {a b c : ℕ}
    {x y : K} (hx : x ∈ trueRiemannRochSpace F K (a • D))
    (hy : y ∈ trueRiemannRochSpace F K (b • D)) (h : a + b ≤ c) :
    x*y ∈ trueRiemannRochSpace F K (c • D) := by
  apply trueSection_mono F (show (a+b) • D ≤ c • D from nsmul_le_nsmul_left hD h)
  rw [add_smul]
  simpa only [pow_one, one_smul] using graphTerm_mem F K hx hy (Q := 1) Nat.zero_lt_one

/-- 单个固定函数只需一次固定的有效除子。 -/
theorem exists_section_budget (x : K) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ x ∈ trueRiemannRochSpace F K D := by
  let D := trueDivisorFinsupp F K x
  refine ⟨-D ⊔ 0, le_sup_right, ?_⟩
  by_cases hx : x = 0
  · rw [hx]; exact Submodule.zero_mem _
  apply (mem_trueRiemannRochSpace_iff F K hx).mpr
  intro P
  have h : -D ≤ -D ⊔ 0 := le_sup_left
  exact neg_le_iff_add_nonneg.mp (show -D P ≤ (-D ⊔ 0) P from h P)

open PowerSeries

/-- 同一个有效除子约束所有 Hasse 系数；随阶数增长的只有倍数。 -/
def LinearTaylorPoles (f : PowerSeries K) : Prop :=
  ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧
    ∀ n : ℕ, coeff n f ∈ trueRiemannRochSpace F K ((n+1) • D)

theorem linearTaylorPoles_C (x : K) : LinearTaylorPoles F (C x) := by
  obtain ⟨D, hD, hx⟩ := exists_section_budget F x
  refine ⟨D, hD, fun n => ?_⟩
  by_cases hn : n = 0
  · simpa [hn] using hx
  · simp [coeff_C, hn]

theorem linearTaylorPoles_X : LinearTaylorPoles F (X : PowerSeries K) := by
  obtain ⟨D, hD, hx⟩ := exists_section_budget F (1 : K)
  refine ⟨D, hD, fun n => ?_⟩
  rw [coeff_X]
  split
  · exact trueSection_mono F (by simpa using nsmul_le_nsmul_left hD (show 1 ≤ n+1 by omega)) hx
  · exact Submodule.zero_mem _

variable {F} {f g : PowerSeries K}

theorem LinearTaylorPoles.add (hf : LinearTaylorPoles F f) (hg : LinearTaylorPoles F g) :
    LinearTaylorPoles F (f+g) := by
  obtain ⟨D, hd, hf⟩ := hf
  obtain ⟨E, he, hg⟩ := hg
  refine ⟨D+E, add_nonneg hd he, fun n => ?_⟩
  rw [map_add, smul_add]
  exact Submodule.add_mem _ (trueSection_mono F (le_add_of_nonneg_right (smul_nonneg (Nat.zero_le _) he)) (hf n))
    (trueSection_mono F (le_add_of_nonneg_left (smul_nonneg (Nat.zero_le _) hd)) (hg n))

theorem LinearTaylorPoles.mul (hf : LinearTaylorPoles F f) (hg : LinearTaylorPoles F g) :
    LinearTaylorPoles F (f*g) := by
  obtain ⟨D, hd, hf⟩ := hf
  obtain ⟨E, he, hg⟩ := hg
  refine ⟨D+E, add_nonneg hd he, fun n => ?_⟩
  rw [coeff_mul, smul_add]
  apply Submodule.sum_mem
  intro p hp
  have ha := mem_antidiagonal.mp hp
  have h₁ := trueSection_mono F (nsmul_le_nsmul_left hd (show p.1+1 ≤ n+1 by omega)) (hf p.1)
  have h₂ := trueSection_mono F (nsmul_le_nsmul_left he (show p.2+1 ≤ n+1 by omega)) (hg p.2)
  simpa only [pow_one, one_smul] using graphTerm_mem F K h₁ h₂ (Q := 1) Nat.zero_lt_one

theorem LinearTaylorPoles.neg (hf : LinearTaylorPoles F f) : LinearTaylorPoles F (-f) := by
  obtain ⟨D, hd, hf⟩ := hf
  exact ⟨D, hd, fun n => by rw [map_neg]; exact Submodule.neg_mem _ (hf n)⟩

theorem LinearTaylorPoles.pow (hf : LinearTaylorPoles F f) (i : ℕ) :
    LinearTaylorPoles F (f^i) := by
  induction i with
  | zero => simpa using linearTaylorPoles_C F (1 : K)
  | succ i ih => rw [pow_succ]; exact ih.mul hf

private theorem uniform_budget {ι : Type*} (s : Finset ι) (a : ι → PowerSeries K)
    (ha : ∀ i ∈ s, LinearTaylorPoles F (a i)) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ i ∈ s, ∀ n : ℕ,
      coeff n (a i) ∈ trueRiemannRochSpace F K ((n+1) • D) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨D, hd, h⟩ := ih fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨E, he, h'⟩ := ha i (mem_insert_self ..)
    refine ⟨D+E, add_nonneg hd he, fun j hj n => ?_⟩
    rw [smul_add]
    rcases mem_insert.mp hj with rfl | hj
    · exact trueSection_mono F (le_add_of_nonneg_left (smul_nonneg (Nat.zero_le _) hd)) (h' n)
    · exact trueSection_mono F (le_add_of_nonneg_right (smul_nonneg (Nat.zero_le _) he)) (h j hj n)

private theorem pole_pow_zero (hf : constantCoeff f = 0) {i t : ℕ} (h : t < i) :
    coeff t (f^i) = 0 := by
  have hdiv : (X : PowerSeries K)^i ∣ f^i := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) _
  exact (X_pow_dvd_iff.mp hdiv) t h

private theorem pole_pow_budget {D : Place F K →₀ ℤ} (hd : 0 ≤ D)
    (hf : constantCoeff f = 0) {n : ℕ}
    (ih : ∀ t < n, coeff t f ∈ trueRiemannRochSpace F K ((3*t-1) • D))
    (i t : ℕ) (ht : t ≤ n) (hi : i = 1 → t < n) :
    coeff t (f^i) ∈ trueRiemannRochSpace F K ((3*t-i) • D) := by
  induction i generalizing t with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · apply (mem_trueRiemannRochSpace_iff F K one_ne_zero).mpr
      intro P
      have h := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
      rw [map_one] at h
      rw [h, Finsupp.zero_apply, add_zero]
      exact (show 0 ≤ (3*t-0) • D from smul_nonneg (Nat.zero_le _) hd) P
    · exact Submodule.zero_mem _
  | succ i rec =>
    by_cases h : i = 0
    · subst i
      rw [pow_one]
      exact ih t (hi rfl)
    rw [pow_succ, coeff_mul]
    apply Submodule.sum_mem
    intro p hp
    have ha := mem_antidiagonal.mp hp
    by_cases h₁ : p.1 < i
    · rw [pole_pow_zero hf h₁, zero_mul]; exact Submodule.zero_mem _
    by_cases h₂ : p.2 = 0
    · rw [h₂, coeff_zero_eq_constantCoeff, hf, mul_zero]; exact Submodule.zero_mem _
    exact pole_product F hd (rec p.1 (by omega) (by omega)) (ih p.2 (by omega)) (by omega)

/-- 系数本身允许随展开阶数线性增长。只要一次项的常数系数为零，
固定点递推只消耗已经证明的较低阶系数。 -/
theorem linearTaylorPoles_of_fixed_point (p : (PowerSeries K)[X])
    (hp : ∀ i, LinearTaylorPoles F (p.coeff i)) (h₁ : constantCoeff (p.coeff 1) = 0)
    (hf : constantCoeff f = 0) (he : p.eval f = f) : LinearTaylorPoles F f := by
  obtain ⟨D, hd, ha⟩ := uniform_budget (range (p.natDegree+1)) p.coeff (fun i _ => hp i)
  have h (n : ℕ) : coeff n f ∈ trueRiemannRochSpace F K ((3*n-1) • D) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · rw [hn, coeff_zero_eq_constantCoeff, hf]; exact Submodule.zero_mem _
      rw [← he, Polynomial.eval_eq_sum_range, map_sum]
      apply Submodule.sum_mem
      intro i hi
      rw [coeff_mul]
      apply Submodule.sum_mem
      intro a hmem
      have hs := mem_antidiagonal.mp hmem
      by_cases ht : a.2 < i
      · rw [pole_pow_zero hf ht, mul_zero]; exact Submodule.zero_mem _
      by_cases hu : i = 1 ∧ a.1 = 0
      · rw [hu.1, hu.2, coeff_zero_eq_constantCoeff, h₁, zero_mul]
        exact Submodule.zero_mem _
      by_cases hz : i = 0 ∧ a.2 ≠ 0
      · rw [hz.1, pow_zero, coeff_one, ite_eq_right hz.2, mul_zero]
        exact Submodule.zero_mem _
      exact pole_product F hd (ha i hi a.1)
        (pole_pow_budget hd hf ih i a.2 (by omega) (by omega)) (by omega)
  refine ⟨3 • D, smul_nonneg (by decide : 0 ≤ (3 : ℕ)) hd, fun n => ?_⟩
  rw [smul_smul]
  exact trueSection_mono F (nsmul_le_nsmul_left hd (by omega)) (h n)

private theorem linearTaylorPoles_sum {ι : Type*} (s : Finset ι) (a : ι → PowerSeries K)
    (ha : ∀ i ∈ s, LinearTaylorPoles F (a i)) : LinearTaylorPoles F (∑ i ∈ s, a i) := by
  obtain ⟨D, hd, h⟩ := uniform_budget s a ha
  refine ⟨D, hd, fun n => ?_⟩
  rw [map_sum]
  exact Submodule.sum_mem _ fun i hi => h i hi n

private theorem linearTaylorPoles_eval (p : (PowerSeries K)[X])
    (hp : ∀ i, LinearTaylorPoles F (p.coeff i)) (hf : LinearTaylorPoles F f) :
    LinearTaylorPoles F (p.eval f) := by
  rw [Polynomial.eval_eq_sum_range]
  exact linearTaylorPoles_sum _ _ fun i _ => (hp i).mul (hf.pow i)

private theorem linearTaylorPoles_taylor (p : (PowerSeries K)[X])
    (hp : ∀ i, LinearTaylorPoles F (p.coeff i)) (a : K) (n : ℕ) :
    LinearTaylorPoles F ((Polynomial.taylor (C a) p).coeff n) := by
  rw [Polynomial.taylor_coeff]
  apply linearTaylorPoles_eval _ _ (linearTaylorPoles_C F a)
  intro i
  rw [Polynomial.hasseDeriv_coeff]
  simpa only [map_natCast] using
    (linearTaylorPoles_C F ((Nat.choose (i+n) n : ℕ) : K)).mul (hp (i+n))

/-- 简根处的隐式展开。导数只在函数域里求逆；这个逆函数在坏位置
的全部极点都收入固定除子，因此不要求每个局部环中的导数都是单位。 -/
theorem linearTaylorPoles_of_simple_root (p : (PowerSeries K)[X])
    (hp : ∀ i, LinearTaylorPoles F (p.coeff i)) (he : p.eval f = 0)
    (hd : constantCoeff ((Polynomial.derivative p).eval f) ≠ 0) :
    LinearTaylorPoles F f := by
  let a := constantCoeff f
  let u := f - C a
  let d := constantCoeff ((Polynomial.derivative p).eval f)
  let t := Polynomial.taylor (C a) p
  let q := Polynomial.X - Polynomial.C (C d⁻¹) * t
  have hu : constantCoeff u = 0 := by simp [u, a]
  have heq : u + C a = f := sub_add_cancel _ _
  have hq (i : ℕ) : LinearTaylorPoles F (q.coeff i) := by
    unfold q
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_add_neg]
    refine LinearTaylorPoles.add ?_ (((linearTaylorPoles_C F d⁻¹).mul
      (linearTaylorPoles_taylor p hp a i)).neg)
    rw [Polynomial.coeff_X]
    split
    · simpa using linearTaylorPoles_C F (1 : K)
    · simpa using linearTaylorPoles_C F (0 : K)
  have h₁ : constantCoeff (q.coeff 1) = 0 := by
    have ht : constantCoeff (t.coeff 1) = d := by
      unfold t d
      rw [Polynomial.taylor_coeff_one, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range f, map_sum, map_sum]
      simp [a]
    unfold q
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
      map_sub, map_one, map_mul, constantCoeff_C, ht, inv_mul_cancel₀ (show d ≠ 0 from hd), sub_self]
  have hfix : q.eval u = u := by
    unfold q t
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.taylor_eval,
      heq, he, mul_zero, sub_zero]
  have h := (linearTaylorPoles_of_fixed_point q hq h₁ hu hfix).add (linearTaylorPoles_C F a)
  rwa [heq] at h

end FormalDerivativeRiemann.GeneralFunctionField
