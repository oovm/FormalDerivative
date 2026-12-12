import FormalDerivativeRiemann.ProjectionJetDimensions

/-!
# 同一辅助函数的逐阶消失、图上非零与极点预算
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open FunctionField FormalDerivative Finset PowerSeries
open scoped Polynomial RatFunc Classical

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option linter.unusedSectionVars false

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {K} {R ι : Type*} [CommRing R] [Algebra K R] [Fintype ι]

/-- 极点预算由同一对线性系决定，禁止事后按零点选除子。 -/
def HasProjectionWitness (b : PowerBasis F⟮X⟯ K) (τ : K →+* PowerSeries R)
    (e m c : ℕ) : Prop :=
  ∃ (N : ℕ) (A B : Place F K →₀ ℤ) (x : Fin b.dim × Fin (N+1) → K),
    0 ≤ A ∧ 0 ≤ B ∧ trueDegreeOf F K A < ((m^2 : ℕ) : ℤ) ∧
    trueDegreeOf F K B ≤ ((m*e + c : ℕ) : ℤ) ∧
    (∀ i, x i ∈ trueRiemannRochSpace F K A) ∧
    (∀ i, projectionFamily F b N i ∈ trueRiemannRochSpace F K B) ∧
    (∀ j < m, ∑ i, x i • coeff j (τ (projectionFamily F b N i)) = 0) ∧
    (∑ i, x i * (projectionFamily F b N i)^(m^2)) ≠ 0 ∧
    (∑ i, x i * (projectionFamily F b N i)^(m^2)) ∈
      trueRiemannRochSpace F K (A + m^2 • B) ∧
    trueDegreeOf F K (A + m^2 • B) ≤ ((m^2 - 1 + m^2 * (m*e+c) : ℕ) : ℤ)

/-- 给定各阶坐标的统一极点控制，严格维数余量和图上非零性都由此构造。 -/
theorem exists_projection_witness (hfull : FullConstantField F K)
    (b : PowerBasis F⟮X⟯ K) (τ : K →+* PowerSeries R) (U : Module.Basis ι K R)
    {E D : Place F K →₀ ℤ} (he : 0 ≤ E)
    (hE : trueDegreeOf F K E = (Module.finrank F⟮X⟯ K : ℤ))
    (hx : algebraMap F⟮X⟯ K RatFunc.X ∈ trueRiemannRochSpace F K E) (hd : 0 ≤ D)
    (ht : ∀ (N j : ℕ) (i : Fin b.dim) (k : ℕ), k ≤ N → ∀ l, U.repr
      (coeff j (τ ((algebraMap F⟮X⟯ K RatFunc.X)^k * b.basis i))) l ∈
      trueRiemannRochSpace F K (N • E + (j+1) • D)) :
    ∃ c M : ℕ, ∀ m r : ℕ, M ≤ m → Fintype.card F ^ r = m^2 →
      HasProjectionWitness F b τ (Fintype.card ι) m c := by
  obtain ⟨C, hc, hC⟩ := projection_family_sections F b he hx
  let d := Module.finrank F⟮X⟯ K
  let e := Fintype.card ι
  let g := (trueDegreeOf F K C).toNat + 1
  let a := e * (trueDegreeOf F K D).toNat
  let t := e^2 + a + 1
  refine ⟨t + g, e * (t + 2*g) + g*t + g + 1, ?_⟩
  intro m r hm hq
  have hm0 : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) hm
  have hm1 : m ≤ m^2 := by rw [sq]; exact Nat.le_mul_of_pos_left m hm0
  have hcq : (trueDegreeOf F K C).toNat < m^2 := by unfold g at hm; omega
  obtain ⟨A, ha, hA, hdim⟩ :=
    exists_projection_first_factor F K hfull b hc he hE hC hcq
  let N := (m*e+t) / d
  obtain ⟨hN, hcard⟩ := projection_block_rounding (m*e+t) d Module.finrank_pos
  let B := C + N • E
  have hB : trueDegreeOf F K B ≤ ((m*e+(t+g) : ℕ) : ℤ) := by
    unfold B
    rw [trueDegreeOf_add, trueDegreeOf_nsmul_graph, hE]
    have hcast : (N : ℤ) * (d : ℤ) ≤ ((m*e+t : ℕ) : ℤ) := by exact_mod_cast hN
    change trueDegreeOf F K C + (N : ℤ) * (d : ℤ) ≤ _
    unfold g
    omega
  let y := fun i : Fin b.dim × Fin (N+1) => τ (projectionFamily F b N i)
  let V := jetVanishing F A U y
  have hinit : m^2 * (m*e+t) ≤ Module.finrank F (V 0) + g * (m*e+t) :=
    projection_jet_initial F K hfull b ha hdim hcard.le U y
  have hstep (j : ℕ) (hj : j < m) :
      Module.finrank F (V j) ≤ Module.finrank F (V (j+1)) + jetStepCost m e t g a := by
    have hpos : 0 ≤ N • E + (j+1) • D :=
      add_nonneg (smul_nonneg (Nat.zero_le _) he) (smul_nonneg (Nat.zero_le _) hd)
    have hs := jetVanishing_step F A U y hfull ha hpos j
      (fun i l => ht N j i.1 i.2.val (Nat.le_of_lt_succ i.2.isLt) l)
    exact hs.trans (Nat.add_le_add_left (projection_jet_cost F K hfull ha he hd hj hA hE
      (e := e) (b := t) (g := g) hN) _)
  obtain ⟨z, hz, hn⟩ := exists_nonzero_of_jet_filtration V
    (m := m) (g := g) (e := e) (c := a) (b := t) (show e^2 + a < t by exact Nat.lt_succ_self _) (by omega) hinit hstep
  let x := fun i : Fin b.dim × Fin (N+1) => (z i).val
  have hne : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hn (funext fun i => Subtype.ext (h i))
  have hf := graph_sum_ne_zero_of_independent_powers F K hfull x (projectionFamily F b N)
    (FiniteField.frobeniusAlgHom F K ^ r) (iterate_finiteFrobenius_apply F K r)
    (fun i => (z i).property) (by rwa [hq]) (independent_projectionFamily F b N) hne
  rw [hq] at hf
  refine ⟨N, A, B, x, ha, add_nonneg hc (smul_nonneg (Nat.zero_le _) he), hA, hB,
    fun i => (z i).property, hC N, (mem_jetVanishing_iff F A U y m z).mp hz, hf, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ =>
      graphTerm_mem F K (z i).property (hC N i) (pow_pos hm0 2)
  · rw [trueDegreeOf_add, trueDegreeOf_nsmul_graph, Nat.cast_add, Nat.cast_mul]
    exact add_le_add (by omega) (mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg _))

end FormalDerivativeRiemann.GeneralFunctionField
