import FormalDerivativeRiemann.DiagonalJetReduction

/-!
# 截断同余的代数运算与局部单位消去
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

variable {z w : K} {u v : PowerSeries K}

theorem JetMatch.add (hu : JetMatch P z m u x) (hv : JetMatch P z m v y) :
    JetMatch P z m (u+v) (x+y) := by
  refine ⟨fun n => by rw [map_add]; exact (hu.series n).add (hv.series n),
    hu.value.add hv.value, ?_⟩
  rw [jetValue_eq_eval, map_add, Polynomial.eval_add, ← jetValue_eq_eval, ← jetValue_eq_eval]
  convert hu.error.add hv.error using 1
  ring

theorem jetMatch_const (hx : orderAtLeast F K P 0 x) (z : K) (hm : 0 < m) :
    JetMatch P z m (C x) x := by
  refine ⟨?_, hx, Or.inl ?_⟩
  · intro i
    rw [coeff_C]
    split
    · exact hx
    · exact Or.inl rfl
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [jetValue_eq_eval, trunc_C, Polynomial.eval_C, sub_self]

theorem jetMatch_zero (P : Place F K) (z : K) (m : ℕ) : JetMatch P z m 0 0 := by
  exact ⟨fun n => Or.inl (map_zero _), Or.inl rfl, Or.inl (by simp [jetValue])⟩

theorem jetMatch_sum {ι : Type*} (s : Finset ι) (a : ι → PowerSeries K) (b : ι → K)
    (h : ∀ i ∈ s, JetMatch P z m (a i) (b i)) :
    JetMatch P z m (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using jetMatch_zero P z m
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

/-- 同一多项式两端的系数可以经过不同环同态，只需核对有限个系数。 -/
theorem jetMatch_eval_map {S : Type*} [CommRing S] (p : S[X])
    (σ : S →+* PowerSeries K) (φ : S →+* K)
    (hm : 0 < m) (hz : orderAtLeast F K P 1 z)
    (hc : ∀ i ∈ range (p.natDegree+1), JetMatch P z m (σ (p.coeff i)) (φ (p.coeff i)))
    (hu : JetMatch P z m u x) :
    JetMatch P z m ((p.map σ).eval u) ((p.map φ).eval x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Polynomial.eval₂_eq_sum_range]
  exact jetMatch_sum _ _ _ fun i hi => (hc i hi).mul (hu.pow hz hm i) hz

/-- 若 w 已知是单位，且 y 与 w 模一阶相同，则 y 不可能有正阶。 -/
theorem not_positive_of_near_unit (hw : w ≠ 0) (hi : orderAtLeast F K P 0 w⁻¹)
    (hwy : orderAtLeast F K P 1 (w-y)) : ¬ orderAtLeast F K P 1 y := by
  intro hy
  have h := (hwy.add hy).mul hi
  rw [sub_add_cancel, mul_inv_cancel₀ hw, add_zero] at h
  have h1 := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
  rw [map_one] at h1
  have hh := h.resolve_left one_ne_zero
  simp [h1] at hh

theorem orderAtLeast.cancel_right (h : orderAtLeast F K P a (x*y))
    (hy : ¬ orderAtLeast F K P 1 y) : orderAtLeast F K P a x := by
  by_cases hx : x = 0
  · exact Or.inl hx
  have hn : y ≠ 0 := fun he => hy (Or.inl he)
  have hle : ¬ 1 ≤ trueDivisorFinsupp F K y P := fun he => hy (Or.inr he)
  have h' := h.resolve_left (mul_ne_zero hx hn)
  rw [trueDivisorFinsupp_mul F K hx hn, Finsupp.add_apply] at h'
  right
  omega

/-- 在模 m 阶下，乘积消失且第二因子在模一阶下非零，则第一因子消失。 -/
theorem jetValue_cancel_right (hu : JetIntegral P u) (hv : JetIntegral P v)
    (hz : orderAtLeast F K P 1 z) (hm : 0 < m)
    (h : orderAtLeast F K P m (jetValue z m (u*v)))
    (hunit : ¬ orderAtLeast F K P 1 (constantCoeff v)) :
    orderAtLeast F K P m (jetValue z m u) := by
  have hprod := (jetValue_mul_order hu hv hz m).add h
  rw [sub_add_cancel] at hprod
  apply hprod.cancel_right
  intro hy
  have htail : orderAtLeast F K P 1 (jetValue z m v - constantCoeff v) := by
    have h0 : 0 ∈ range m := mem_range.mpr hm
    unfold jetValue
    rw [← add_sum_erase _ _ h0, coeff_zero_eq_constantCoeff, pow_zero, mul_one, add_sub_cancel_left]
    apply orderAtLeast.sum
    intro j hj
    have hj0 := (mem_erase.mp hj).1
    exact ((hv j).mul (hz.pow j)).weaken (by omega)
  exact hunit (by simpa using hy.sub htail)

end FormalDerivativeRiemann.GeneralFunctionField
