import FormalDerivativeRiemann.ResidueIndependence

/-!
# 实际闭点上的局部同余

取任意剩余域基，统一除以其中一个基向量后提升到局部环。
公共缩放不改变乘法坐标，指定的基向量则可以提升成 1。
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

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

attribute [local instance] Ideal.Quotient.field

/-- 剩余映射的核在真实位置上至少消失一阶。 -/
theorem orderAtLeast_of_residue_zero (P : FinitePlace F K)
    (x : codimLocalSub (K := K) P) (hx : codimResMap (K := K) P x = 0) :
    orderAtLeast F K (.inl P) 1 (x : K) := by
  by_cases h0 : (x : K) = 0
  · exact Or.inl h0
  right
  rw [trueDivisorFinsupp_inl, principalDivisor_eq_placeOrder F K P h0, placeOrder]
  have hv := (codimResMap_eq_zero_iff (K := K) P x).mp hx
  have hn := (Valuation.ne_zero_iff (P.valuation K)).mpr h0
  have hexp := WithZero.exp_log hn
  have hlt : WithZero.log (P.valuation K (x : K)) < 0 :=
    WithZero.exp_lt_exp.mp (by rw [hexp, WithZero.exp_zero]; exact hv)
  omega

/-- 归一化后选择局部提升；特定一项在局部环内就等于 1。 -/
theorem exists_normalized_residue_lift (P : FinitePlace F K)
    (b : Module.Basis ι F (ringOfIntegers F K ⧸ P.asIdeal)) (j : ι) :
    ∃ w : ι → codimLocalSub (K := K) P, w j = 1 ∧
      ∀ i, codimResMap (K := K) P (w i) = b i / b j := by
  classical
  choose w hw using fun i => Ideal.Quotient.mk_surjective (b i / b j)
  refine ⟨fun i => if i = j then 1 else algebraMap (ringOfIntegers F K)
    (codimLocalSub (K := K) P) (w i), by simp, ?_⟩
  intro i
  by_cases hi : i = j
  · subst i; simp [div_self (b.ne_zero j)]
  · simpa only [ite_eq_right hi, codimResMap_algebraMap] using hw i

set_option synthInstance.maxHeartbeats 240000 in
theorem residue_coordinate_order (P : FinitePlace F K)
    (b : Module.Basis ι F (ringOfIntegers F K ⧸ P.asIdeal)) (j : ι)
    (w : ι → codimLocalSub (K := K) P)
    (hw : ∀ i, codimResMap (K := K) P (w i) = b i / b j)
    (v : κ → codimLocalSub (K := K) P) (i : ι) (s : κ) :
    orderAtLeast F K (.inl P) 1
      ((∑ k, residueCoordinates b (fun a => codimResMap (K := K) P (v a)) i s k • (w k : K))
        - (w i : K) * (v s : K)) := by
  have hFBK : IsScalarTower F (ringOfIntegers F K) K := twoChart_f_b0_k_tower F K
  let R := ringOfIntegers F K
  let S := codimLocalSub (K := K) P
  let ρ := codimResMap (K := K) P
  let a := residueCoordinates b (fun d => ρ (v d)) i s
  let z : S := (∑ k, algebraMap R S (algebraMap F R (a k)) * w k) - w i * v s
  have hz : ρ z = 0 := by
    unfold z ρ
    erw [map_sub (codimResMap (K := K) P) _ _, map_sum, map_mul, hw, sub_eq_zero]
    calc
      _ = (∑ k, a k • b k) / b j := by
        rw [Finset.sum_div]
        refine sum_congr rfl fun k _ => ?_
        rw [map_mul, codimResMap_algebraMap, hw, Algebra.smul_def, ← mul_div_assoc]
        rfl
      _ = _ := by
        unfold a residueCoordinates
        rw [b.sum_repr, div_mul_eq_mul_div]
  have he : (z : K) = (∑ k, a k • (w k : K)) - (w i : K) * (v s : K) := by
    change S.val z = _
    unfold z
    erw [map_sub S.val, map_sum, map_mul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [map_mul, Algebra.smul_def, IsScalarTower.algebraMap_apply F (ringOfIntegers F K) K]
    rfl
  have h := orderAtLeast_of_residue_zero F K P z hz
  rw [he] at h
  exact h

/-- 利用实际位置的剩余域和核，无需再输入坐标同余或矩阵非奇异性。 -/
theorem graph_sum_ne_zero_of_local_unit
    (hfull : FullConstantField F K) (P : FinitePlace F K)
    (u : κ → K) (v : κ → codimLocalSub (K := K) P)
    {A : Place F K →₀ ℤ} {Q : ℕ} (φ : K →ₐ[F] K) (hφ : ∀ x, φ x = x^Q)
    (hu : ∀ s, u s ∈ trueRiemannRochSpace F K A)
    (hA : trueDegreeOf F K A < (Q : ℤ))
    (hind : LinearIndependent F u) (hv : ∃ s, v s = 1) :
    ∑ s, φ (v s : K) * u s ≠ 0 := by
  classical
  let E := ringOfIntegers F K ⧸ P.asIdeal
  have _ : Module.Finite F (ringOfIntegers F K ⧸ P.asIdeal) :=
    idealQuotient_finiteDimensional F K P.asIdeal P.ne_bot
  have _ := Module.finite_of_finite F (M := ringOfIntegers F K ⧸ P.asIdeal)
  let _ : Fintype (ringOfIntegers F K ⧸ P.asIdeal) := Fintype.ofFinite _
  let b := Module.finBasis F E
  let j : Fin (Module.finrank F E) := ⟨0, Module.finrank_pos⟩
  obtain ⟨w, hwj, hw⟩ := exists_normalized_residue_lift F K P b j
  let t := fun s => codimResMap (K := K) P (v s)
  have ht : ∃ s, t s ≠ 0 := by
    obtain ⟨s, hs⟩ := hv
    exact ⟨s, by simp [t, hs]⟩
  exact graph_sum_ne_zero_of_residue_coordinates F K hfull b t u (fun s => (v s : K))
    (fun i => (w i : K)) (P := .inl P) φ hφ hu rfl hA j (by rw [hwj]; rfl)
    (residue_coordinate_order F K P b j w hw v) hind ht

/-- 在同一位置将整个有限族除以一个最小阶项。等价地，它的乘法赋值最大。 -/
theorem exists_normalized_local_family (P : FinitePlace F K) (y : κ → K)
    (hy : ∃ i, y i ≠ 0) :
    ∃ (d : K) (v : κ → codimLocalSub (K := K) P), d ≠ 0 ∧
      (∃ j, v j = 1) ∧ ∀ i, (v i : K) * d = y i := by
  classical
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset κ) (fun k => P.valuation K (y k))
    ⟨i, mem_univ _⟩
  have hj0 : P.valuation K (y j) ≠ 0 := by
    have h := (Valuation.ne_zero_iff (P.valuation K)).mpr hi
    exact ne_of_gt ((zero_lt_iff.mpr h).trans_le (hj i (mem_univ _)))
  have hd := (Valuation.ne_zero_iff (P.valuation K)).mp hj0
  have hmem (k : κ) : y k / y j ∈ codimLocalSub (K := K) P := by
    apply mem_codimLocalSub_of_valuation_le_one
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr hj0)]
    exact hj k (mem_univ _)
  refine ⟨y j, fun k => ⟨y k / y j, hmem k⟩, hd, ⟨j, ?_⟩, fun k => div_mul_cancel₀ _ hd⟩
  exact Subtype.ext (div_self hd)

/-- 不再要求调用者给一个局部整的系数族、特殊位置或指定单位。 -/
theorem graph_sum_ne_zero_of_independent_coeffs
    (hfull : FullConstantField F K) (u y : κ → K)
    {A : Place F K →₀ ℤ} {Q : ℕ} (φ : K →ₐ[F] K) (hφ : ∀ x, φ x = x^Q)
    (hu : ∀ s, u s ∈ trueRiemannRochSpace F K A)
    (hA : trueDegreeOf F K A < (Q : ℤ))
    (hind : LinearIndependent F u) (hy : ∃ i, y i ≠ 0) :
    ∑ i, φ (y i) * u i ≠ 0 := by
  obtain ⟨P⟩ := finitePlace_nonempty F K
  obtain ⟨d, v, hd, hv, he⟩ := exists_normalized_local_family F K P y hy
  have h := graph_sum_ne_zero_of_local_unit F K hfull P u v φ hφ hu hA hind hv
  have he' : (∑ i, φ (y i) * u i) = (∑ i, φ (v i : K) * u i) * φ d := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← he i, map_mul]
    ring
  rw [he']
  exact mul_ne_zero h ((map_ne_zero_iff _ φ.injective).mpr hd)

/-- 对任意系数重新选基；系数本身不必线性无关。 -/
theorem graph_sum_ne_zero_of_independent_powers
    (hfull : FullConstantField F K) (x y : κ → K)
    {A : Place F K →₀ ℤ} {Q : ℕ} (φ : K →ₐ[F] K) (hφ : ∀ t, φ t = t^Q)
    (hx : ∀ i, x i ∈ trueRiemannRochSpace F K A)
    (hA : trueDegreeOf F K A < (Q : ℤ))
    (hy : LinearIndependent F y) (hne : ∃ i, x i ≠ 0) :
    ∑ i, x i * (y i)^Q ≠ 0 := by
  classical
  let W := Submodule.span F (Set.range x)
  have _ : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range x)
  let b := Module.finBasis F W
  let z (i : κ) : W := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  let u := fun j => (b j : K)
  let c := fun i j => b.repr (z i) j
  let t := fun j => ∑ i, c i j • y i
  have hw : W ≤ trueRiemannRochSpace F K A := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact hx i)
  have hu : ∀ j, u j ∈ trueRiemannRochSpace F K A := fun j => hw (b j).property
  have hi : LinearIndependent F u :=
    b.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.injective_subtype)
  have hc (i : κ) : ∑ j, c i j • u j = x i := by
    have h := congrArg W.subtype (b.sum_repr (z i))
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  have ht : ∃ j, t j ≠ 0 := by
    by_contra! hall
    obtain ⟨i, hxi⟩ := hne
    have hzero (j) : c i j = 0 :=
      Fintype.linearIndependent_iff.mp hy (fun k => c k j) (hall j) i
    apply hxi
    rw [← hc i]
    simp [hzero]
  have he : (∑ i, x i * (y i)^Q) = ∑ j, φ (t j) * u j := by
    simp only [t, map_sum, map_smul, Finset.sum_mul]
    simp only [hφ]
    rw [sum_comm (f := fun j i => (c i j • (y i)^Q) * u j)]
    refine sum_congr rfl fun i _ => ?_
    rw [← hc i, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [Algebra.smul_def]
    ring
  rw [he]
  exact graph_sum_ne_zero_of_independent_coeffs F K hfull u t φ hφ hu hA hi ht

theorem iterate_finiteFrobenius_apply (r : ℕ) (x : K) :
    (FiniteField.frobeniusAlgHom F K ^ r) x = x ^ (Fintype.card F ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ' (FiniteField.frobeniusAlgHom F K), pow_succ (Fintype.card F), pow_mul]
    change ((FiniteField.frobeniusAlgHom F K ^ r) x) ^ Fintype.card F = _
    rw [ih]

/-- 完整常数域上，任意线性无关的第二因子都可用于图限制。无需一次位置。 -/
theorem graphEval_injective_of_full_constants
    (hfull : FullConstantField F K) {A B : Place F K →₀ ℤ}
    (y : κ → trueRiemannRochSpace F K B) (r : ℕ)
    (hA : trueDegreeOf F K A < ((Fintype.card F ^ r : ℕ) : ℤ))
    (hy : LinearIndependent F (fun i => (y i).val)) :
    Function.Injective (graphEval F K y (pow_pos (Fintype.card_pos (α := F)) r) A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have hn : ∃ i, (x i).val ≠ 0 := by
    by_contra! hall
    exact h (funext fun i => Subtype.ext (hall i))
  exact graph_sum_ne_zero_of_independent_powers F K hfull (fun i => (x i).val)
    (fun i => (y i).val) (FiniteField.frobeniusAlgHom F K ^ r)
    (iterate_finiteFrobenius_apply F K r) (fun i => (x i).property) hA hy hn
    (congrArg Subtype.val hx)

/-- 以任意线性无关族替换 S111a 的异阶族。消失空间由具体对应给出。 -/
theorem exists_graph_section_of_full_constants
    (hfull : FullConstantField F K) {A B : Place F K →₀ ℤ}
    (y : κ → trueRiemannRochSpace F K B) (r : ℕ)
    (hA : trueDegreeOf F K A < ((Fintype.card F ^ r : ℕ) : ℤ))
    (hy : LinearIndependent F (fun i => (y i).val))
    {m e b g c : ℕ} (hQ : Fintype.card F ^ r = m^2)
    (V : ℕ → Submodule F (κ → trueRiemannRochSpace F K A))
    (hb : e^2 + c < b) (hm : e * (b + 2*g) + g*b < m)
    (hzero : m^2 * (m*e + b) ≤ Module.finrank F (V 0) + g * (m*e + b))
    (hstep : ∀ j < m, Module.finrank F (V j) ≤
      Module.finrank F (V (j+1)) + jetStepCost m e b g c) :
    ∃ x ∈ V m, (∑ i, (x i).val * (y i).val ^ (m^2)) ≠ 0 := by
  obtain ⟨x, hx, hn⟩ := exists_nonzero_of_jet_filtration V hb hm hzero hstep
  refine ⟨x, hx, ?_⟩
  rw [← hQ]
  intro hz
  apply hn
  apply graphEval_injective_of_full_constants F K hfull y r hA hy
  rw [map_zero]
  exact Subtype.ext hz

end FormalDerivativeRiemann.GeneralFunctionField
