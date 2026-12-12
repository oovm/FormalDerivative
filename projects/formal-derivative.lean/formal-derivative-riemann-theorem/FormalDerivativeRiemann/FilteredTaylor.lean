import FormalDerivativeRiemann.ResidualTaylor

/-!
# 可乘过滤下的形式展开

递推只需加法封闭、乘法预算相加和固定元素的有限预算。
这使同一证明可用于真实位置空间和剩余分支的乘法矩阵。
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

/-- 每层是加法子群，不要求分支映射对第一因子 K 线性。 -/
structure PoleFiltration where
  level : (Place F K →₀ ℤ) → AddSubgroup K
  mono : ∀ {D E}, D ≤ E → level D ≤ level E
  mul : ∀ {D E} {x y : K}, x ∈ level D → y ∈ level E → x*y ∈ level (D+E)
  one : 1 ∈ level 0
  covers : ∀ x, ∃ D, 0 ≤ D ∧ x ∈ level D

namespace PoleFiltration

variable {F} (P : PoleFiltration F (K := K))

private theorem pole_product {D : Place F K →₀ ℤ} (hD : 0 ≤ D) {a b c : ℕ}
    {x y : K} (hx : x ∈ P.level (a • D)) (hy : y ∈ P.level (b • D))
    (h : a + b ≤ c) : x*y ∈ P.level (c • D) := by
  apply P.mono (nsmul_le_nsmul_left hD h)
  rw [add_smul]
  exact P.mul hx hy

open PowerSeries

/-- 同一个有效除子约束所有 Hasse 系数；随阶数增长的只有倍数。 -/
def Bounded (f : PowerSeries K) : Prop :=
  ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧
    ∀ n : ℕ, coeff n f ∈ P.level ((n+1) • D)

theorem bounded_C (x : K) : Bounded P (C x) := by
  obtain ⟨D, hD, hx⟩ := P.covers x
  refine ⟨D, hD, fun n => ?_⟩
  by_cases hn : n = 0
  · simpa [hn] using hx
  · simp [coeff_C, hn]

theorem bounded_X : Bounded P (X : PowerSeries K) := by
  obtain ⟨D, hD, hx⟩ := P.covers (1 : K)
  refine ⟨D, hD, fun n => ?_⟩
  rw [coeff_X]
  split
  · exact P.mono (by simpa using nsmul_le_nsmul_left hD (show 1 ≤ n+1 by omega)) hx
  · exact AddSubgroup.zero_mem _

variable {P} {f g : PowerSeries K}

theorem Bounded.add (hf : Bounded P f) (hg : Bounded P g) :
    Bounded P (f+g) := by
  obtain ⟨D, hd, hf⟩ := hf
  obtain ⟨E, he, hg⟩ := hg
  refine ⟨D+E, add_nonneg hd he, fun n => ?_⟩
  rw [map_add, smul_add]
  exact AddSubgroup.add_mem _ (P.mono (le_add_of_nonneg_right (smul_nonneg (Nat.zero_le _) he)) (hf n))
    (P.mono (le_add_of_nonneg_left (smul_nonneg (Nat.zero_le _) hd)) (hg n))

theorem Bounded.mul (hf : Bounded P f) (hg : Bounded P g) :
    Bounded P (f*g) := by
  obtain ⟨D, hd, hf⟩ := hf
  obtain ⟨E, he, hg⟩ := hg
  refine ⟨D+E, add_nonneg hd he, fun n => ?_⟩
  rw [coeff_mul, smul_add]
  apply AddSubgroup.sum_mem
  intro p hp
  have ha := mem_antidiagonal.mp hp
  have h₁ := P.mono (nsmul_le_nsmul_left hd (show p.1+1 ≤ n+1 by omega)) (hf p.1)
  have h₂ := P.mono (nsmul_le_nsmul_left he (show p.2+1 ≤ n+1 by omega)) (hg p.2)
  exact P.mul h₁ h₂

theorem Bounded.neg (hf : Bounded P f) : Bounded P (-f) := by
  obtain ⟨D, hd, hf⟩ := hf
  exact ⟨D, hd, fun n => by rw [map_neg]; exact AddSubgroup.neg_mem _ (hf n)⟩

theorem Bounded.pow (hf : Bounded P f) (i : ℕ) :
    Bounded P (f^i) := by
  induction i with
  | zero => simpa using bounded_C P (1 : K)
  | succ i ih => rw [pow_succ]; exact ih.mul hf

private theorem uniform_budget {ι : Type*} (s : Finset ι) (a : ι → PowerSeries K)
    (ha : ∀ i ∈ s, Bounded P (a i)) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ i ∈ s, ∀ n : ℕ,
      coeff n (a i) ∈ P.level ((n+1) • D) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨D, hd, h⟩ := ih fun j hj => ha j (mem_insert_of_mem hj)
    obtain ⟨E, he, h'⟩ := ha i (mem_insert_self ..)
    refine ⟨D+E, add_nonneg hd he, fun j hj n => ?_⟩
    rw [smul_add]
    rcases mem_insert.mp hj with rfl | hj
    · exact P.mono (le_add_of_nonneg_left (smul_nonneg (Nat.zero_le _) hd)) (h' n)
    · exact P.mono (le_add_of_nonneg_right (smul_nonneg (Nat.zero_le _) he)) (h j hj n)

private theorem pole_pow_zero (hf : constantCoeff f = 0) {i t : ℕ} (h : t < i) :
    coeff t (f^i) = 0 := by
  have hdiv : (X : PowerSeries K)^i ∣ f^i := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hf) _
  exact (X_pow_dvd_iff.mp hdiv) t h

private theorem pole_pow_budget {D : Place F K →₀ ℤ} (hd : 0 ≤ D)
    (hf : constantCoeff f = 0) {n : ℕ}
    (ih : ∀ t < n, coeff t f ∈ P.level ((3*t-1) • D))
    (i t : ℕ) (ht : t ≤ n) (hi : i = 1 → t < n) :
    coeff t (f^i) ∈ P.level ((3*t-i) • D) := by
  induction i generalizing t with
  | zero =>
    rw [pow_zero, coeff_one]
    split
    · exact P.mono (smul_nonneg (Nat.zero_le _) hd) P.one
    · exact AddSubgroup.zero_mem _
  | succ i rec =>
    by_cases h : i = 0
    · subst i
      rw [pow_one]
      exact ih t (hi rfl)
    rw [pow_succ, coeff_mul]
    apply AddSubgroup.sum_mem
    intro p hp
    have ha := mem_antidiagonal.mp hp
    by_cases h₁ : p.1 < i
    · rw [pole_pow_zero hf h₁, zero_mul]; exact AddSubgroup.zero_mem _
    by_cases h₂ : p.2 = 0
    · rw [h₂, coeff_zero_eq_constantCoeff, hf, mul_zero]; exact AddSubgroup.zero_mem _
    exact pole_product P hd (rec p.1 (by omega) (by omega)) (ih p.2 (by omega)) (by omega)

/-- 系数本身允许随展开阶数线性增长。只要一次项的常数系数为零，
固定点递推只消耗已经证明的较低阶系数。 -/
theorem bounded_of_fixed_point (p : (PowerSeries K)[X])
    (hp : ∀ i, Bounded P (p.coeff i)) (h₁ : constantCoeff (p.coeff 1) = 0)
    (hf : constantCoeff f = 0) (he : p.eval f = f) : Bounded P f := by
  obtain ⟨D, hd, ha⟩ := uniform_budget (range (p.natDegree+1)) p.coeff (fun i _ => hp i)
  have h (n : ℕ) : coeff n f ∈ P.level ((3*n-1) • D) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · rw [hn, coeff_zero_eq_constantCoeff, hf]; exact AddSubgroup.zero_mem _
      rw [← he, Polynomial.eval_eq_sum_range, map_sum]
      apply AddSubgroup.sum_mem
      intro i hi
      rw [coeff_mul]
      apply AddSubgroup.sum_mem
      intro a hmem
      have hs := mem_antidiagonal.mp hmem
      by_cases ht : a.2 < i
      · rw [pole_pow_zero hf ht, mul_zero]; exact AddSubgroup.zero_mem _
      by_cases hu : i = 1 ∧ a.1 = 0
      · rw [hu.1, hu.2, coeff_zero_eq_constantCoeff, h₁, zero_mul]
        exact AddSubgroup.zero_mem _
      by_cases hz : i = 0 ∧ a.2 ≠ 0
      · rw [hz.1, pow_zero, coeff_one, ite_eq_right hz.2, mul_zero]
        exact AddSubgroup.zero_mem _
      exact pole_product P hd (ha i hi a.1)
        (pole_pow_budget hd hf ih i a.2 (by omega) (by omega)) (by omega)
  refine ⟨3 • D, smul_nonneg (by decide : 0 ≤ (3 : ℕ)) hd, fun n => ?_⟩
  rw [smul_smul]
  exact P.mono (nsmul_le_nsmul_left hd (by omega)) (h n)

private theorem bounded_sum {ι : Type*} (s : Finset ι) (a : ι → PowerSeries K)
    (ha : ∀ i ∈ s, Bounded P (a i)) : Bounded P (∑ i ∈ s, a i) := by
  obtain ⟨D, hd, h⟩ := uniform_budget s a ha
  refine ⟨D, hd, fun n => ?_⟩
  rw [map_sum]
  exact AddSubgroup.sum_mem _ fun i hi => h i hi n

private theorem bounded_eval (p : (PowerSeries K)[X])
    (hp : ∀ i, Bounded P (p.coeff i)) (hf : Bounded P f) :
    Bounded P (p.eval f) := by
  rw [Polynomial.eval_eq_sum_range]
  exact bounded_sum _ _ fun i _ => (hp i).mul (hf.pow i)

private theorem bounded_taylor (p : (PowerSeries K)[X])
    (hp : ∀ i, Bounded P (p.coeff i)) (a : K) (n : ℕ) :
    Bounded P ((Polynomial.taylor (C a) p).coeff n) := by
  rw [Polynomial.taylor_coeff]
  apply bounded_eval _ _ (bounded_C P a)
  intro i
  rw [Polynomial.hasseDeriv_coeff]
  simpa only [map_natCast] using
    (bounded_C P ((Nat.choose (i+n) n : ℕ) : K)).mul (hp (i+n))

/-- 简根处的隐式展开。导数只在函数域里求逆；这个逆函数在坏位置
的全部极点都收入固定除子，因此不要求每个局部环中的导数都是单位。 -/
theorem bounded_of_simple_root (p : (PowerSeries K)[X])
    (hp : ∀ i, Bounded P (p.coeff i)) (he : p.eval f = 0)
    (hd : constantCoeff ((Polynomial.derivative p).eval f) ≠ 0) :
    Bounded P f := by
  let a := constantCoeff f
  let u := f - C a
  let d := constantCoeff ((Polynomial.derivative p).eval f)
  let t := Polynomial.taylor (C a) p
  let q := Polynomial.X - Polynomial.C (C d⁻¹) * t
  have hu : constantCoeff u = 0 := by simp [u, a]
  have heq : u + C a = f := sub_add_cancel _ _
  have hq (i : ℕ) : Bounded P (q.coeff i) := by
    unfold q
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_add_neg]
    refine Bounded.add ?_ (((bounded_C P d⁻¹).mul
      (bounded_taylor p hp a i)).neg)
    rw [Polynomial.coeff_X]
    split
    · simpa using bounded_C P (1 : K)
    · simpa using bounded_C P (0 : K)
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
  have h := (bounded_of_fixed_point q hq h₁ hu hfix).add (bounded_C P a)
  rwa [heq] at h

theorem bounded_of_quotient {u v w : PowerSeries K} (hu : Bounded P u)
    (hv : Bounded P v) (hv0 : constantCoeff v ≠ 0) (he : v*w = u) :
    Bounded P w := by
  let p := Polynomial.C v * Polynomial.X - Polynomial.C u
  apply bounded_of_simple_root p
  · intro i
    unfold p
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
      sub_eq_add_neg]
    have hz : Bounded P (0 : PowerSeries K) := by simpa using bounded_C P (0 : K)
    have ho : Bounded P (1 : PowerSeries K) := by simpa using bounded_C P (1 : K)
    exact (hv.mul (by split <;> assumption)).add (Bounded.neg (by split <;> assumption))
  · simp [p, he]
  · simpa [p] using hv0

variable (P) (σ : K →+* PowerSeries K)

private theorem bounded_ratFunc
    (h0 : ∀ a : K, constantCoeff (σ a) = a)
    (hx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c))) (r : F⟮X⟯) :
    Bounded P (σ (algebraMap F⟮X⟯ K r)) := by
  let ι := algebraMap F[X] F⟮X⟯
  let j := algebraMap F⟮X⟯ K
  have hpoly (p : F[X]) : Bounded P (σ (j (ι p))) := by
    unfold j ι
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, map_add]
      exact hp.add hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, map_mul, map_pow, map_mul, map_pow, hc, hx]
      exact (bounded_C P _).mul (((bounded_C P _).add (bounded_X P)).pow n)
  induction r using RatFunc.induction_on with
  | f p q hq =>
    have hne : ι q ≠ 0 := RatFunc.algebraMap_ne_zero hq
    apply bounded_of_quotient (hpoly p) (hpoly q)
    · rw [h0]
      exact (map_ne_zero_iff j (algebraMap F⟮X⟯ K).injective).mpr hne
    · change σ (j (ι q)) * σ (j (ι p / ι q)) = σ (j (ι p))
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hne]

/-- 对每个固定函数，所有阶的系数都在 L((n+1)D) 中。D 与 n 无关。 -/
theorem bounded_projection
    (h0 : ∀ a : K, constantCoeff (σ a) = a)
    (hx : σ (algebraMap F⟮X⟯ K RatFunc.X) =
      C (algebraMap F⟮X⟯ K RatFunc.X) + X)
    (hc : ∀ c : F, σ (algebraMap F⟮X⟯ K (RatFunc.C c)) =
      C (algebraMap F⟮X⟯ K (RatFunc.C c))) (a : K) :
    Bounded P (σ a) := by
  let φ := σ.comp (algebraMap F⟮X⟯ K)
  let p := minpoly F⟮X⟯ a
  apply bounded_of_simple_root (p.map φ)
  · intro i
    rw [Polynomial.coeff_map]
    exact bounded_ratFunc P σ h0 hx hc _
  · unfold φ p
    rw [Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  · have hs : p.Separable := Algebra.IsSeparable.isSeparable F⟮X⟯ a
    unfold φ
    rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, h0]
    exact hs.aeval_derivative_ne_zero (minpoly.aeval _ _)

variable {D E : Place F K →₀ ℤ}

/-- 展开乘积的每一项都用同一个预算，不按分解 n=i+j 的数量累加。 -/
theorem coeff_product_section {f g : PowerSeries K} {n : ℕ}
    (hf : ∀ i ≤ n, coeff i f ∈ P.level D)
    (hg : ∀ i ≤ n, coeff i g ∈ P.level E) :
    coeff n (f*g) ∈ P.level (D+E) := by
  rw [coeff_mul]
  apply AddSubgroup.sum_mem
  intro a ha
  have h := mem_antidiagonal.mp ha
  exact P.mul (hf a.1 (by omega)) (hg a.2 (by omega))

/-- 用任意事先给定的 x 的有效极点预算，保持其精确倍数。 -/
theorem coeff_shift_power_section {x : K} (he : 0 ≤ E)
    (hx : x ∈ P.level E) (k n : ℕ) :
    coeff n ((C x + X)^k) ∈ P.level (k • E) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one, zero_smul]
    split
    · exact P.one
    · exact AddSubgroup.zero_mem _
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    apply coeff_product_section P (fun i _ => ih i)
    intro i _
    rw [map_add, coeff_C, coeff_X]
    apply AddSubgroup.add_mem
    · split
      · exact hx
      · exact AddSubgroup.zero_mem _
    · split
      · exact P.mono he (P.one)
      · exact AddSubgroup.zero_mem _

theorem uniform_family_budget {ι : Type*} [Fintype ι] (v : ι → PowerSeries K)
    (hv : ∀ i, Bounded P (v i)) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ i, ∀ n : ℕ,
      coeff n (v i) ∈ P.level ((n+1) • D) := by
  choose D hd h using hv
  refine ⟨∑ i, D i, Finset.sum_nonneg (fun i _ => hd i), fun i n => ?_⟩
  have hi : D i ≤ ∑ j, D j := Finset.single_le_sum (f := D) (fun j _ => hd j) (mem_univ i)
  exact P.mono (smul_le_smul_of_nonneg_left hi (Nat.zero_le _)) (h i n)

/-- 先固定 v 和投影极点 E，取得 D 后才选择截断次数 N 和展开阶数 n。 -/
theorem projection_family_budget {ι : Type*} [Fintype ι] (v : ι → K)
    (σ : K →+* PowerSeries K) (hv : ∀ i, Bounded P (σ (v i)))
    {x : K} (hx : σ x = C x + X) (he : 0 ≤ E) (hxe : x ∈ P.level E) :
    ∃ D : Place F K →₀ ℤ, 0 ≤ D ∧ ∀ (N n : ℕ) (i : ι) (k : ℕ), k ≤ N →
      coeff n (σ (x^k * v i)) ∈ P.level (N • E + (n+1) • D) := by
  obtain ⟨D, hd, h⟩ := uniform_family_budget P (fun i => σ (v i)) hv
  refine ⟨D, hd, fun N n i k hk => ?_⟩
  rw [map_mul, map_pow, hx]
  apply coeff_product_section P
  · exact fun j _ => P.mono (nsmul_le_nsmul_left he hk)
      (coeff_shift_power_section P he hxe k j)
  · exact fun j hj => P.mono (nsmul_le_nsmul_left hd (Nat.succ_le_succ hj)) (h i j)

end PoleFiltration

end FormalDerivativeRiemann.GeneralFunctionField
