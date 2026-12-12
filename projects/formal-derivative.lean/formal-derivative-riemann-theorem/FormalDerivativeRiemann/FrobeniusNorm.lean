import FormalDerivativeRiemann.FrobeniusGraph
import FormalDerivativeElementary.FunctionField.RiemannRochCodim

/-!
# 闭点剩余域的范数矩阵与图上消失阶

按列追踪极点和额外零阶。局部计算允许零项；只有非零行列式才应用乘积公式。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {ι : Type*} {P : Place F K} {a b : ℤ} {x y : K}

/-- 零函数满足任意局部下界，避免对零套用非零函数的阶公式。 -/
def orderAtLeast (P : Place F K) (a : ℤ) (x : K) : Prop :=
  x = 0 ∨ a ≤ trueDivisorFinsupp F K x P

variable {F K}

theorem orderAtLeast.add (hx : orderAtLeast F K P a x) (hy : orderAtLeast F K P a y) :
    orderAtLeast F K P a (x+y) := by
  by_cases hx0 : x = 0
  · rwa [hx0, zero_add]
  by_cases hy0 : y = 0
  · rwa [hy0, add_zero]
  by_cases h : x + y = 0
  · exact Or.inl h
  exact Or.inr ((le_min (hx.resolve_left hx0) (hy.resolve_left hy0)).trans
    (trueDivisorFinsupp_add_ge_min F K hx0 hy0 h P))

theorem orderAtLeast.mul (hx : orderAtLeast F K P a x) (hy : orderAtLeast F K P b y) :
    orderAtLeast F K P (a+b) (x*y) := by
  rcases hx with rfl | hx
  · exact Or.inl (zero_mul _)
  rcases hy with rfl | hy
  · exact Or.inl (mul_zero _)
  by_cases h : x*y = 0
  · exact Or.inl h
  right
  rw [trueDivisorFinsupp_mul F K (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
    Finsupp.add_apply]
  exact add_le_add hx hy

theorem orderAtLeast.sum (s : Finset ι) (z : ι → K)
    (h : ∀ i ∈ s, orderAtLeast F K P a (z i)) :
    orderAtLeast F K P a (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (sum_empty)
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem orderAtLeast.prod (s : Finset ι) (z : ι → K) (w : ι → ℤ)
    (h : ∀ i ∈ s, orderAtLeast F K P (w i) (z i)) :
    orderAtLeast F K P (∑ i ∈ s, w i) (∏ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hone := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
    rw [map_one] at hone
    right
    simp [hone]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem orderAtLeast.sign (hx : orderAtLeast F K P a x) (u : ℤˣ) :
    orderAtLeast F K P a (u • x) := by
  rcases Int.units_eq_one_or u with h | h
  · simpa [h] using hx
  rw [h, Units.smul_def]
  simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
  have hn := trueDivisorFinsupp_const F K (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
  rw [map_neg, map_one] at hn
  have hneg : orderAtLeast F K P 0 (-1 : K) := Or.inr (by rw [hn]; simp)
  simpa only [zero_add, neg_one_mul] using hneg.mul hx

variable [Fintype ι] [DecidableEq ι]

theorem orderAtLeast.det (M : Matrix ι ι K) (w : ι → ℤ)
    (h : ∀ i j, orderAtLeast F K P (w j) (M i j)) :
    orderAtLeast F K P (∑ j, w j) M.det := by
  rw [Matrix.det_apply]
  apply orderAtLeast.sum
  intro σ _
  exact (orderAtLeast.prod univ (fun j => M (σ j) j) w (fun j _ => h _ _)).sign _

variable (F K) {A : Place F K →₀ ℤ}

/-- 统一极点预算在取行列式时乘以矩阵阶数。 -/
theorem det_mem_trueRiemannRochSpace (M : Matrix ι ι K)
    (h : ∀ i j, M i j ∈ trueRiemannRochSpace F K A) :
    M.det ∈ trueRiemannRochSpace F K (Fintype.card ι • A) := by
  by_cases hd : M.det = 0
  · rw [hd]; exact Submodule.zero_mem _
  apply (mem_trueRiemannRochSpace_iff F K hd).mpr
  intro R
  have hb (i j : ι) : orderAtLeast F K R (-(A R)) (M i j) := by
    by_cases h0 : M i j = 0
    · exact Or.inl h0
    have := (mem_trueRiemannRochSpace_iff F K h0).mp (h i j) R
    right; omega
  have hh := (orderAtLeast.det M (fun _ => -(A R)) hb).resolve_left hd
  rw [sum_const, card_univ, nsmul_eq_mul, mul_neg] at hh
  rw [Finsupp.smul_apply, nsmul_eq_mul]
  omega

/-- 归一化的一列组合多消失 Q 阶，则行列式也多消失 Q 阶。 -/
theorem det_order_of_column (M : Matrix ι ι K) (c : ι → K) (j : ι) (hc : c j = 1)
    (h : ∀ i k, M i k ∈ trueRiemannRochSpace F K A) {Q : ℕ}
    (hv : ∀ i, orderAtLeast F K P ((Q : ℤ) - A P) (∑ k, c k * M i k)) :
    orderAtLeast F K P ((Q : ℤ) - (Fintype.card ι : ℤ) * A P) M.det := by
  let w := fun k : ι => (if k = j then (Q : ℤ) else 0) - A P
  have hw : ∑ k, w k = (Q : ℤ) - (Fintype.card ι : ℤ) * A P := by
    simp [w, sum_sub_distrib]
  rw [← hw, ← one_smul K M.det, ← hc, ← Matrix.det_updateCol_sum]
  apply orderAtLeast.det
  intro i k
  by_cases hk : k = j
  · subst k
    simpa [w, Matrix.updateCol_self] using hv i
  rw [Matrix.updateCol_ne hk]
  by_cases hz : M i k = 0
  · exact Or.inl hz
  right
  have hh := (mem_trueRiemannRochSpace_iff F K hz).mp (h i k) P
  simp only [w, ite_eq_right hk]
  omega

theorem trueDegreeOf_nsmul_graph (n : ℕ) (D : Place F K →₀ ℤ) :
    trueDegreeOf F K (n • D) = (n : ℤ) * trueDegreeOf F K D := by
  induction n with
  | zero => simp [trueDegreeOf_zero]
  | succ n ih =>
    rw [succ_nsmul, trueDegreeOf_add, ih, Nat.cast_succ, add_mul, one_mul]

/-- 位置次数与矩阵阶数相同，行列式的局部下界与全局上界中该因子消去。 -/
theorem det_zero_of_high_column (M : Matrix ι ι K) (c : ι → K) (j : ι) (hc : c j = 1)
    (h : ∀ i k, M i k ∈ trueRiemannRochSpace F K A) {Q : ℕ}
    (hp : truePlaceDegree F K P = (Fintype.card ι : ℤ))
    (hA : trueDegreeOf F K A < (Q : ℤ))
    (hv : ∀ i, orderAtLeast F K P ((Q : ℤ) - A P) (∑ k, c k * M i k)) :
    M.det = 0 := by
  by_contra hd
  have ht := section_order_budget F K hd (det_mem_trueRiemannRochSpace F K M h) P
  rw [Finsupp.smul_apply, nsmul_eq_mul, hp, trueDegreeOf_nsmul_graph, mul_comm _ (Fintype.card ι : ℤ)] at ht
  have hpos : (0 : ℤ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨j⟩
  have hle := le_of_mul_le_mul_left ht hpos
  have hloc := (det_order_of_column F K M c j hc h hv).resolve_left hd
  omega

variable {κ : Type*} [Fintype κ]

/-- M 是剩余域乘法矩阵的线性组合；行指标固定被乘的基向量。 -/
noncomputable def residuePencil (u : κ → K) (a : ι → κ → ι → F) : Matrix ι ι K :=
  Matrix.of fun i k => ∑ s, a i s k • u s

theorem residuePencil_mem (u : κ → K) (a : ι → κ → ι → F)
    (hu : ∀ s, u s ∈ trueRiemannRochSpace F K A) (i k : ι) :
    residuePencil F K u a i k ∈ trueRiemannRochSpace F K A :=
  Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (hu s)

/-- 将局部一次同余提升至 Q 阶。φ 的作用仅在系数上；u 不取幂。 -/
theorem residuePencil_row (u t : κ → K) (b : ι → K) (a : ι → κ → ι → F)
    {Q : ℕ} (φ : K →ₐ[F] K) (hφ : ∀ x, φ x = x^Q)
    (hu : ∀ s, u s ∈ trueRiemannRochSpace F K A)
    (hz : ∑ s, φ (t s) * u s = 0)
    (hlift : ∀ i s, orderAtLeast F K P 1 ((∑ k, a i s k • b k) - b i * t s)) (i : ι) :
    orderAtLeast F K P ((Q : ℤ) - A P) (∑ k, φ (b k) * residuePencil F K u a i k) := by
  let δ (s : κ) := (∑ k, a i s k • b k) - b i * t s
  have he : (∑ k, φ (b k) * residuePencil F K u a i k) = ∑ s, φ (δ s) * u s := by
    simp only [δ, map_sub, map_sum, map_smul, map_mul, sub_mul, sum_sub_distrib,
      residuePencil, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, hz, mul_zero, sub_zero, sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def]
    ring
  rw [he]
  apply orderAtLeast.sum
  intro s _
  have hd : orderAtLeast F K P (Q : ℤ) (φ (δ s)) := by
    by_cases hd0 : δ s = 0
    · exact Or.inl (by rw [hd0, map_zero])
    right
    rw [hφ, trueOrder_pow F K hd0]
    exact le_mul_of_one_le_right (Int.natCast_nonneg _) ((hlift i s).resolve_left hd0)
  have hs : orderAtLeast F K P (-(A P)) (u s) := by
    by_cases hs0 : u s = 0
    · exact Or.inl hs0
    right
    have := (mem_trueRiemannRochSpace_iff F K hs0).mp (hu s) P
    omega
  exact hd.mul hs

/-- 非奇异的剩余域矩阵排除低次系数的图上抵消。 -/
theorem sum_ne_zero_of_residuePencil (u t : κ → K) (b : ι → K) (a : ι → κ → ι → F)
    {Q : ℕ} (φ : K →ₐ[F] K) (hφ : ∀ x, φ x = x^Q)
    (hu : ∀ s, u s ∈ trueRiemannRochSpace F K A)
    (hp : truePlaceDegree F K P = (Fintype.card ι : ℤ))
    (hA : trueDegreeOf F K A < (Q : ℤ)) (j : ι) (hj : b j = 1)
    (hlift : ∀ i s, orderAtLeast F K P 1 ((∑ k, a i s k • b k) - b i * t s))
    (hdet : (residuePencil F K u a).det ≠ 0) :
    ∑ s, φ (t s) * u s ≠ 0 := by
  intro hz
  apply hdet
  exact det_zero_of_high_column F K _ (fun k => φ (b k)) j (by simp [hj])
    (residuePencil_mem F K u a hu) hp hA (residuePencil_row F K u t b a φ hφ hu hz hlift)

end FormalDerivativeRiemann.GeneralFunctionField
