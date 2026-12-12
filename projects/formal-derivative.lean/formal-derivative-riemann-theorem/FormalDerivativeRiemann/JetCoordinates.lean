import FormalDerivativeRiemann.ResidualFamilyPole

/-!
# 逐阶限制的底域维数

第 n 阶的条件是一条剩余代数中的等式。转为坐标后，每个坐标值落入同一
真实位置空间。用限制到上一层的线性映射计算核，不要求各阶满射或独立。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative PowerSeries Finset
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable (F : Type*) {K R ι κ : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]
  [CommRing R] [Algebra K R] [Fintype ι] [Fintype κ]

/-- 重复位置的真实阶恒为零。去掉这些位置的非负预算后截面空间不变。 -/
theorem finite_effective_sections (hfull : FullConstantField F K) {A : Place F K →₀ ℤ}
    (ha : 0 ≤ A) : Module.Finite F (trueRiemannRochSpace F K A) := by
  let D := A.filter (fun P => truePlaceDegree F K P ≠ 0)
  have hd (P : Place F K) : D P = if truePlaceDegree F K P ≠ 0 then A P else 0 :=
    Finsupp.filter_apply ..
  have hz (P : Place F K) (hp : truePlaceDegree F K P = 0) : D P = 0 := by
    simp [hd, hp]
  have hD : 0 ≤ D := by
    intro P
    rw [hd]
    split
    · exact ha P
    · exact le_rfl
  have he : trueRiemannRochSpace F K A = trueRiemannRochSpace F K D := by
    apply le_antisymm
    · intro x hx
      by_cases h : x = 0
      · subst x; exact Submodule.zero_mem _
      apply (mem_trueRiemannRochSpace_iff F K h).mpr
      intro P
      by_cases hp : truePlaceDegree F K P = 0
      · rw [hz P hp, trueDivisor_eq_zero_at_duplicate F K P hp, add_zero]
      · rw [hd, ite_eq_left hp]
        exact (mem_trueRiemannRochSpace_iff F K h).mp hx P
    · apply trueSection_mono
      intro P
      rw [hd]
      split
      · exact le_rfl
      · exact ha P
  rw [he]
  let _ := finite_trueSections F K hfull hz (n := (trueDegreeOf F K D).toNat)
    (Int.toNat_of_nonneg (trueDegreeOf_nonneg F K hD)).symm
  exact Module.Finite.of_finite

variable (A : Place F K →₀ ℤ) (B : Module.Basis ι K R) (y : κ → PowerSeries R)

/-- 第 n 阶的真实坐标，定义不依赖任何秩估计。 -/
noncomputable def jetCoordinates (n : ℕ) :
    (κ → trueRiemannRochSpace F K A) →ₗ[F] (ι → K) where
  toFun x j := ∑ i, (x i).val * B.repr (coeff n (y i)) j
  map_add' x z := by ext j; simp [add_mul, sum_add_distrib]
  map_smul' c x := by ext j; simp [Finset.smul_sum]

noncomputable def jetVanishing : ℕ → Submodule F (κ → trueRiemannRochSpace F K A)
  | 0 => ⊤
  | n+1 => jetVanishing n ⊓ LinearMap.ker (jetCoordinates F A B y n)

theorem jetCoordinates_eq_zero_iff (n : ℕ) (x : κ → trueRiemannRochSpace F K A) :
    jetCoordinates F A B y n x = 0 ↔ ∑ i, (x i).val • coeff n (y i) = 0 := by
  rw [B.ext_elem_iff, funext_iff]
  simp [jetCoordinates, map_sum, Finsupp.finsetSum_apply, Finsupp.smul_apply]

theorem mem_jetVanishing_iff (m : ℕ) (x : κ → trueRiemannRochSpace F K A) :
    x ∈ jetVanishing F A B y m ↔
    ∀ n < m, ∑ i, (x i).val • coeff n (y i) = 0 := by
  induction m with
  | zero => simp [jetVanishing]
  | succ m ih =>
    rw [jetVanishing, Submodule.mem_inf, ih, LinearMap.mem_ker, jetCoordinates_eq_zero_iff,
      Nat.forall_lt_succ_right]

private theorem step_rank {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Module.Finite F V] [Module.Finite F W]
    (U : Submodule F V) (T : V →ₗ[F] W) :
    Module.finrank F U ≤ Module.finrank F (U ⊓ T.ker : Submodule F V) + Module.finrank F W := by
  have hin := (T.domRestrict U).finrank_range_add_finrank_ker
  have hout := (T.domRestrict U).range.finrank_le
  rw [← Submodule.finrank_map_subtype_eq U (T.domRestrict U).ker,
    LinearMap.ker_domRestrict, Submodule.map_comap_subtype] at hin
  omega

/-- 把坐标限制到预算空间后计算秩。前面诸阶即使相关也不影响上界。 -/
theorem jetVanishing_step (hfull : FullConstantField F K) (ha : 0 ≤ A)
    {D : Place F K →₀ ℤ} (hd : 0 ≤ D) (n : ℕ)
    (hb : ∀ i j, B.repr (coeff n (y i)) j ∈ trueRiemannRochSpace F K D) :
    Module.finrank F (jetVanishing F A B y n) ≤
      Module.finrank F (jetVanishing F A B y (n+1)) +
      Fintype.card ι * Module.finrank F (trueRiemannRochSpace F K (A+D)) := by
  let _ := finite_effective_sections F hfull ha
  let _ := finite_effective_sections F hfull (add_nonneg ha hd)
  let V := jetVanishing F A B y n
  let L := trueRiemannRochSpace F K (A+D)
  let J := jetCoordinates F A B y n
  have hm (x : κ → trueRiemannRochSpace F K A) (j : ι) : J x j ∈ L := by
    apply Submodule.sum_mem
    intro i _
    exact (sectionFiltration F).mul (D := A) (E := D)
      (x := (x i).val) (y := B.repr (coeff n (y i)) j) (x i).property (hb i j)
  let T : (κ → trueRiemannRochSpace F K A) →ₗ[F] (ι → L) :=
    { toFun := fun x j => ⟨J x j, hm x j⟩
      map_add' := fun x z => funext fun j => Subtype.ext (congrFun (J.map_add x z) j)
      map_smul' := fun c x => funext fun j => Subtype.ext (congrFun (J.map_smul c x) j) }
  have hk : T.ker = J.ker := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact ⟨fun h => funext fun j => congrArg Subtype.val (congrFun h j),
      fun h => funext fun j => Subtype.ext (congrFun h j)⟩
  have h := step_rank F (V := κ → trueRiemannRochSpace F K A) (W := ι → L) V T
  rw [hk, Module.finrank_pi_fintype] at h
  simp only [sum_const, card_univ, smul_eq_mul] at h
  exact h

end FormalDerivativeRiemann.GeneralFunctionField
