import FormalDerivativeRiemann.ProjectionSectionFamily

/-!
# 用整数截断取得严格的截面维数余量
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

/-- 用商和余数保留 d 个方向的整块，截断误差至多一块。 -/
theorem projection_block_rounding (n d : ℕ) (hd : 0 < d) :
    n / d * d ≤ n ∧ n < d * (n / d + 1) := by
  have h := Nat.mod_add_div n d
  have h' := Nat.mod_lt n hd
  rw [Nat.mul_add, mul_one, Nat.mul_comm (n / d)]
  omega

/-- A 的次数严格小于 Q，维数损失只依赖固定基的极点。 -/
theorem exists_projection_first_factor (hfull : FullConstantField F K)
    (b : PowerBasis F⟮X⟯ K) {C E : Place F K →₀ ℤ}
    (hc : 0 ≤ C) (he : 0 ≤ E)
    (hdeg : trueDegreeOf F K E = (Module.finrank F⟮X⟯ K : ℤ))
    (hfamily : ∀ N i, projectionFamily F b N i ∈ trueRiemannRochSpace F K (C + N • E))
    {Q : ℕ} (hQ : (trueDegreeOf F K C).toNat < Q) :
    ∃ A : Place F K →₀ ℤ, 0 ≤ A ∧ trueDegreeOf F K A < (Q : ℤ) ∧
      Q ≤ Module.finrank F (trueRiemannRochSpace F K A) + ((trueDegreeOf F K C).toNat + 1) := by
  let d := Module.finrank F⟮X⟯ K
  let t := Q - ((trueDegreeOf F K C).toNat + 1)
  let k := t / d
  have hpos : 0 < d := Module.finrank_pos
  obtain ⟨hl, hu⟩ := projection_block_rounding t d hpos
  have ha : 0 ≤ C + k • E := add_nonneg hc (smul_nonneg (Nat.zero_le _) he)
  have hdim := projection_family_dim F hfull b k ha (hfamily k)
  have hc0 := trueDegreeOf_nonneg F K hc
  refine ⟨C + k • E, ha, ?_, ?_⟩
  · rw [trueDegreeOf_add, trueDegreeOf_nsmul_graph, hdeg]
    have hl' : (k : ℤ) * (d : ℤ) ≤ (t : ℤ) := by exact_mod_cast hl
    change trueDegreeOf F K C + (k : ℤ) * (d : ℤ) < (Q : ℤ)
    unfold t at hl'
    omega
  · change d * (k+1) ≤ _ at hdim
    change t < d * (k+1) at hu
    unfold t at hu
    omega

theorem projection_jet_initial {R ι : Type*} [CommRing R] [Algebra K R] [Fintype ι]
    (hfull : FullConstantField F K) (b : PowerBasis F⟮X⟯ K)
    {A : Place F K →₀ ℤ} (ha : 0 ≤ A) {Q g t N : ℕ}
    (hA : Q ≤ Module.finrank F (trueRiemannRochSpace F K A) + g)
    (hN : t ≤ Module.finrank F⟮X⟯ K * (N+1))
    (B : Module.Basis ι K R) (y : Fin b.dim × Fin (N+1) → PowerSeries R) :
    Q * t ≤ Module.finrank F (jetVanishing F A B y 0) + g * t := by
  let _ := finite_effective_sections F hfull ha
  rw [jetVanishing, finrank_top, Module.finrank_pi_fintype]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  rw [b.finrank] at hN
  calc
    _ ≤ _ := Nat.mul_le_mul_right t hA
    _ = t * Module.finrank F (trueRiemannRochSpace F K A) + g*t := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hN) _

/-- 第 j 阶的损失主项为 e·m²，余项对 m 至多线性。 -/
theorem projection_jet_cost (hfull : FullConstantField F K)
    {A E D : Place F K →₀ ℤ} (ha : 0 ≤ A) (he : 0 ≤ E) (hd : 0 ≤ D)
    {m N j e b g : ℕ} (hj : j < m)
    (hA : trueDegreeOf F K A < ((m^2 : ℕ) : ℤ))
    (hE : trueDegreeOf F K E = (Module.finrank F⟮X⟯ K : ℤ))
    (hN : N * Module.finrank F⟮X⟯ K ≤ m*e + b) :
    e * Module.finrank F (trueRiemannRochSpace F K (A + (N • E + (j+1) • D))) ≤
      jetStepCost m e b g (e * (trueDegreeOf F K D).toNat) := by
  have hpos : 0 ≤ A + (N • E + (j+1) • D) :=
    add_nonneg ha (add_nonneg (smul_nonneg (Nat.zero_le _) he) (smul_nonneg (Nat.zero_le _) hd))
  have hr := true_section_dim_le F K hfull hpos
  have hd0 := trueDegreeOf_nonneg F K hd
  have ht := trueDegreeOf_nonneg F K hpos
  have h₁ : (N : ℤ) * (Module.finrank F⟮X⟯ K : ℤ) ≤ ((m*e + b : ℕ) : ℤ) := by
    exact_mod_cast hN
  have h₂ : ((j+1 : ℕ) : ℤ) * trueDegreeOf F K D ≤
      ((m * (trueDegreeOf F K D).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg hd0]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj : ((j+1 : ℕ) : ℤ) ≤ (m : ℤ)) hd0
  rw [trueDegreeOf_add, trueDegreeOf_add, trueDegreeOf_nsmul_graph,
    trueDegreeOf_nsmul_graph, hE] at hr ht
  have hh : Module.finrank F (trueRiemannRochSpace F K (A + (N • E + (j+1) • D))) ≤
      m^2 + m*e + b + g + m * (trueDegreeOf F K D).toNat := by omega
  refine (Nat.mul_le_mul_left e hh).trans_eq ?_
  unfold jetStepCost
  ring

end FormalDerivativeRiemann.GeneralFunctionField
