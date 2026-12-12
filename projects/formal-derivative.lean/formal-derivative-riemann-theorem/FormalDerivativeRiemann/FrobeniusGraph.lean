import FormalDerivativeRiemann.ProjectionDivisor
import FormalDerivativeRiemann.EffectiveLinearSystem

/-!
# Frobenius 图限制的极点预算与非零性

第一因子的全部截面共用次数严格小于 Q 的除子 A。第二因子取 Q 次幂后，
在同一位置上相异的阶至少相隔 Q，故最小阶项不会被第一因子抵消。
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

variable {A B : Place F K →₀ ℤ} {Q : ℕ}

/-- 截面的局部剩余阶，乘以位置次数后也不能超过总预算。 -/
theorem section_order_budget {x : K} (hx : x ≠ 0)
    (ha : x ∈ trueRiemannRochSpace F K A) (P : Place F K) :
    (A P + trueDivisorFinsupp F K x P) * truePlaceDegree F K P ≤ trueDegreeOf F K A := by
  let D := A + trueDivisorFinsupp F K x
  have he : ∀ R, 0 ≤ D R := (mem_trueRiemannRochSpace_iff F K hx).mp ha
  have h : 0 ≤ trueDegreeOf F K (D - Finsupp.single P (D P)) := by
    apply trueDegreeOf_nonneg
    intro R
    by_cases hr : R = P
    · subst R; simp
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hr, sub_zero]
      exact he R
  have hd := trueDegreeOf_add F K (D - Finsupp.single P (D P)) (Finsupp.single P (D P))
  rw [sub_add_cancel, trueDegreeOf_single] at hd
  have ht : trueDegreeOf F K D = trueDegreeOf F K A := by
    rw [show D = A + trueDivisorFinsupp F K x from rfl, trueDegreeOf_add,
      trueDegreeOf_trueDivisorFinsupp F K hx, add_zero]
  change D P * truePlaceDegree F K P ≤ _
  omega

theorem section_order_lt {x : K} (hx : x ≠ 0)
    (ha : x ∈ trueRiemannRochSpace F K A) (hA : trueDegreeOf F K A < (Q : ℤ))
    {P : Place F K} (hp : 0 < truePlaceDegree F K P) :
    A P + trueDivisorFinsupp F K x P < (Q : ℤ) := by
  have h := section_order_budget F K hx ha P
  have h0 := (mem_trueRiemannRochSpace_iff F K hx).mp ha P
  exact lt_of_le_of_lt ((le_mul_of_one_le_right h0 (show 1 ≤ truePlaceDegree F K P by omega)).trans h) hA

theorem trueOrder_pow {x : K} (hx : x ≠ 0) (P : Place F K) (n : ℕ) :
    trueDivisorFinsupp F K (x ^ n) P = (n : ℤ) * trueDivisorFinsupp F K x P := by
  induction n with
  | zero =>
    have h := trueDivisorFinsupp_const F K (one_ne_zero : (1 : F) ≠ 0)
    rw [map_one] at h
    simp [h]
  | succ n ih =>
    rw [pow_succ, trueDivisorFinsupp_mul F K (pow_ne_zero n hx) hx,
      Finsupp.add_apply, ih, Nat.cast_succ, add_mul, one_mul]

/-- 限制到图上的每项均在预先指定的 A + Q B 内。 -/
theorem graphTerm_mem {x y : K} (ha : x ∈ trueRiemannRochSpace F K A)
    (hb : y ∈ trueRiemannRochSpace F K B) (hQ : 0 < Q) :
    x * y^Q ∈ trueRiemannRochSpace F K (A + Q • B) := by
  by_cases hx : x = 0
  · rw [hx, zero_mul]; exact Submodule.zero_mem _
  by_cases hy : y = 0
  · rw [hy, zero_pow hQ.ne', mul_zero]; exact Submodule.zero_mem _
  apply (mem_trueRiemannRochSpace_iff F K (mul_ne_zero hx (pow_ne_zero Q hy))).mpr
  intro P
  rw [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
    trueDivisorFinsupp_mul F K hx (pow_ne_zero Q hy), Finsupp.add_apply, trueOrder_pow F K hy]
  have h₁ := (mem_trueRiemannRochSpace_iff F K hx).mp ha P
  have h₂ := (mem_trueRiemannRochSpace_iff F K hy).mp hb P
  linarith only [h₁, mul_nonneg (Int.natCast_nonneg Q) h₂]

/-- 第二因子阶的严格先后在图上保持。 -/
theorem graphTerm_order_lt {x y u v : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : x ∈ trueRiemannRochSpace F K A) (hb : y ∈ trueRiemannRochSpace F K A)
    (hA : trueDegreeOf F K A < (Q : ℤ))
    {P : Place F K} (hp : 0 < truePlaceDegree F K P)
    (hlt : trueDivisorFinsupp F K u P < trueDivisorFinsupp F K v P) :
    trueDivisorFinsupp F K (x * u^Q) P < trueDivisorFinsupp F K (y * v^Q) P := by
  rw [trueDivisorFinsupp_mul F K hx (pow_ne_zero Q hu), Finsupp.add_apply,
    trueDivisorFinsupp_mul F K hy (pow_ne_zero Q hv), Finsupp.add_apply,
    trueOrder_pow F K hu, trueOrder_pow F K hv]
  have h₁ := section_order_lt F K hx ha hA hp
  have h₂ := (mem_trueRiemannRochSpace_iff F K hy).mp hb P
  have h₃ := mul_le_mul_of_nonneg_left (show trueDivisorFinsupp F K u P + 1 ≤
    trueDivisorFinsupp F K v P by omega) (Int.natCast_nonneg Q)
  linarith only [h₁, h₂, h₃]

private theorem order_lt_sum_of_forall_lt {ι : Type*} (s : Finset ι) (z : ι → K)
    (P : Place F K) (a : ℤ)
    (h : ∀ i ∈ s, z i ≠ 0 → a < trueDivisorFinsupp F K (z i) P)
    (hne : ∑ i ∈ s, z i ≠ 0) :
    a < trueDivisorFinsupp F K (∑ i ∈ s, z i) P := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    rw [sum_insert hi] at hne ⊢
    have hs := ih fun j hj => h j (mem_insert_of_mem hj)
    by_cases hz : z i = 0
    · rw [hz, zero_add] at hne ⊢
      exact hs hne
    have hi' := h i (mem_insert_self ..) hz
    by_cases ht : ∑ j ∈ s, z j = 0
    · rwa [ht, add_zero]
    exact lt_of_lt_of_le (lt_min hi' (hs ht))
      (trueDivisorFinsupp_add_ge_min F K hz ht hne P)

/-- 不允许零系数制造虚假的最小阶：在非零系数支撑中取唯一极小项。 -/
theorem graphSum_ne_zero {ι : Type*} [Fintype ι] (x y : ι → K)
    (ha : ∀ i, x i ∈ trueRiemannRochSpace F K A)
    (hA : trueDegreeOf F K A < (Q : ℤ)) (hy : ∀ i, y i ≠ 0)
    {P : Place F K} (hp : 0 < truePlaceDegree F K P)
    (hsep : Function.Injective fun i => trueDivisorFinsupp F K (y i) P)
    (hx : ∃ i, x i ≠ 0) : ∑ i, x i * y i ^ Q ≠ 0 := by
  let s := univ.filter (fun i => x i ≠ 0)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image s
    (fun j => trueDivisorFinsupp F K (y j) P) hs
  have hxi := (mem_filter.mp hi).2
  let z := fun j => x j * y j ^ Q
  have hzi : z i ≠ 0 := mul_ne_zero hxi (pow_ne_zero Q (hy i))
  change (∑ j, z j) ≠ 0
  intro hz
  have he : ∑ j ∈ univ.erase i, z j = -z i :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ z (mem_univ i)).trans hz)
  have hne : ∑ j ∈ univ.erase i, z j ≠ 0 := he ▸ neg_ne_zero.mpr hzi
  have hlt : trueDivisorFinsupp F K (z i) P <
      trueDivisorFinsupp F K (∑ j ∈ univ.erase i, z j) P := by
    refine order_lt_sum_of_forall_lt F K _ _ _ _ ?_ hne
    intro j hj hzj
    have hxj : x j ≠ 0 := left_ne_zero_of_mul hzj
    have hji := (mem_erase.mp hj).1
    have hm := hmin j (mem_filter.mpr ⟨mem_univ _, hxj⟩)
    exact graphTerm_order_lt F K hxi hxj (hy i) (hy j) (ha i) (ha j) hA hp
      (lt_of_le_of_ne hm fun h => hji (hsep h).symm)
  have hc := trueDivisorFinsupp_const F K (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
  rw [map_neg, map_one] at hc
  rw [he, ← neg_one_mul, trueDivisorFinsupp_mul F K (neg_ne_zero.mpr one_ne_zero) hzi,
    hc, zero_add] at hlt
  exact (lt_irrefl _ hlt)

/-- 直接在两个预定线性系的截面上做图限制，极点预算随之固定。 -/
noncomputable def graphEval {ι : Type*} [Fintype ι]
    (y : ι → trueRiemannRochSpace F K B) (hQ : 0 < Q) (A : Place F K →₀ ℤ) :
    (ι → trueRiemannRochSpace F K A) →ₗ[F] trueRiemannRochSpace F K (A + Q • B) where
  toFun x := ⟨∑ i, (x i).val * (y i).val ^ Q,
    Submodule.sum_mem _ fun i _ => graphTerm_mem F K (x i).property (y i).property hQ⟩
  map_add' x z := by
    apply Subtype.ext
    simp [add_mul, sum_add_distrib]
  map_smul' c x := by
    apply Subtype.ext
    simp [Finset.smul_sum]

theorem graphEval_injective {ι : Type*} [Fintype ι]
    (y : ι → trueRiemannRochSpace F K B) (hQ : 0 < Q)
    (hA : trueDegreeOf F K A < (Q : ℤ)) (hy : ∀ i, (y i).val ≠ 0)
    {P : Place F K} (hp : 0 < truePlaceDegree F K P)
    (hsep : Function.Injective fun i => trueDivisorFinsupp F K (y i).val P) :
    Function.Injective (graphEval F K y hQ A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have hn : ∃ i, (x i).val ≠ 0 := by
    by_contra! hall
    exact h (funext fun i => Subtype.ext (hall i))
  exact graphSum_ne_zero F K (fun i => (x i).val) (fun i => (y i).val)
    (fun i => (x i).property) hA hy hp hsep hn (congrArg Subtype.val hx)

/-- 单个闭点可分离的阶数有严格上限。若次数大于一，不能忽略剩余域维数。 -/
theorem separated_family_card_le {ι : Type*} [Fintype ι]
    (y : ι → trueRiemannRochSpace F K B) (hy : ∀ i, (y i).val ≠ 0)
    {P : Place F K} (hp : 0 < truePlaceDegree F K P)
    (hsep : Function.Injective fun i => trueDivisorFinsupp F K (y i).val P) :
    Fintype.card ι ≤ (trueDegreeOf F K B).toNat / (truePlaceDegree F K P).toNat + 1 := by
  let a (i : ι) := B P + trueDivisorFinsupp F K (y i).val P
  have ha (i : ι) : 0 ≤ a i :=
    (mem_trueRiemannRochSpace_iff F K (hy i)).mp (y i).property P
  have hle (i : ι) : (a i).toNat ≤
      (trueDegreeOf F K B).toNat / (truePlaceDegree F K P).toNat := by
    apply (Nat.le_div_iff_mul_le (show 0 < (truePlaceDegree F K P).toNat by omega)).mpr
    rw [← Int.toNat_mul (ha i) hp.le]
    exact Int.toNat_le_toNat (section_order_budget F K (hy i) (y i).property P)
  let t : ι → Fin ((trueDegreeOf F K B).toNat / (truePlaceDegree F K P).toNat + 1) :=
    fun i => ⟨(a i).toNat, Nat.lt_succ_of_le (hle i)⟩
  have ht : Function.Injective t := by
    intro i j h
    have he : (a i).toNat = (a j).toNat := congrArg Fin.val h
    have hij : a i = a j := by
      have := ha i
      have := ha j
      omega
    exact hsep (add_left_cancel hij)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective t ht

/-- 当第二因子需要 n 个方向而预算至多 n+g 时，单点异阶法最终必须用一次点。 -/
theorem separated_family_forces_degree_one {ι : Type*} [Fintype ι] {n g : ℕ}
    (y : ι → trueRiemannRochSpace F K B) (hy : ∀ i, (y i).val ≠ 0)
    {P : Place F K} (hp : 0 < truePlaceDegree F K P)
    (hsep : Function.Injective fun i => trueDivisorFinsupp F K (y i).val P)
    (hcard : n ≤ Fintype.card ι) (hb : trueDegreeOf F K B ≤ ((n + g : ℕ) : ℤ))
    (hn : g + 2 < n) : truePlaceDegree F K P = 1 := by
  have h := separated_family_card_le F K y hy hp hsep
  have hp' : 0 < (truePlaceDegree F K P).toNat := by omega
  have hle := (Nat.le_div_iff_mul_le hp').mp (show n - 1 ≤
    (trueDegreeOf F K B).toNat / (truePlaceDegree F K P).toNat by omega)
  by_contra hne
  have h₂ := Nat.mul_le_mul_left (n - 1) (show 2 ≤ (truePlaceDegree F K P).toNat by omega)
  omega

/-- 在实际系数空间内逐阶限制。达到预算时，得到的非零截面在图上仍非零。 -/
theorem exists_graph_section_of_filtration {ι : Type*} [Fintype ι]
    {m e b g c : ℕ} (y : ι → trueRiemannRochSpace F K B)
    (hQ : 0 < m^2) (hA : trueDegreeOf F K A < ((m^2 : ℕ) : ℤ))
    (hy : ∀ i, (y i).val ≠ 0)
    {P : Place F K} (hp : 0 < truePlaceDegree F K P)
    (hsep : Function.Injective fun i => trueDivisorFinsupp F K (y i).val P)
    (V : ℕ → Submodule F (ι → trueRiemannRochSpace F K A))
    (hb : e^2 + c < b) (hm : e * (b + 2*g) + g*b < m)
    (hzero : m^2 * (m*e + b) ≤ Module.finrank F (V 0) + g * (m*e + b))
    (hstep : ∀ j < m, Module.finrank F (V j) ≤
      Module.finrank F (V (j+1)) + jetStepCost m e b g c) :
    ∃ x ∈ V m, (graphEval F K y hQ A x).val ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := exists_nonzero_of_jet_filtration V hb hm hzero hstep
  refine ⟨x, hx, fun hz => hne (graphEval_injective F K y hQ hA hy hp hsep ?_)⟩
  rw [map_zero]
  exact Subtype.ext hz

end FormalDerivativeRiemann.GeneralFunctionField
