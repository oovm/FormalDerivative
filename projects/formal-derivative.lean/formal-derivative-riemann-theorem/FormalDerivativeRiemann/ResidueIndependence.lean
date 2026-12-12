import FormalDerivativeRiemann.FrobeniusNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# 完整常数域阻止剩余域基在 K 上退化

对最短关系取剩余域基数次幂，再消去一个非零系数。所有系数比均为
F 上代数元，故来自 F。由此在共同扩域内检验剩余域乘法矩阵的左核。
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open Finset Matrix
open scoped Classical Polynomial

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

variable {F K E Ω : Type*} [Field F] [Field K] [Field E] [Field Ω]
  [Algebra F K] [Algebra F E] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  [Fintype E] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- 在完整常数域条件下，有限剩余域的底域线性无关族在 K 上仍独立。 -/
theorem residue_independent_over_functionField (hfull : FullConstantField F K)
    (ρ : E →ₐ[F] Ω) (v : ι → E) (hv : LinearIndependent F v) :
    LinearIndependent K (fun i => ρ (v i)) := by
  classical
  let _ : Algebra E Ω := ρ.toAlgebra
  let N := Fintype.card E
  let σ := FiniteField.frobeniusAlgHom E Ω
  let R := fun a : ι → K => ∑ i, algebraMap K Ω (a i) * ρ (v i)
  have haux (s : Finset ι) (a : ι → K) (hs : ∀ i ∉ s, a i = 0)
      (hz : R a = 0) : ∀ i, a i = 0 := by
    induction s using Finset.strongInductionOn generalizing a with
    | _ s ih =>
      by_cases h : ∀ i, a i = 0
      · exact h
      push Not at h
      obtain ⟨j, hj⟩ := h
      have hjs : j ∈ s := by by_contra h'; exact hj (hs j h')
      let b : ι → K := fun i => a i / a j
      have hbj : b j = 1 := div_self hj
      have hb : R b = 0 := by
        calc
          R b = R a / algebraMap K Ω (a j) := by
            unfold R b
            rw [Finset.sum_div]
            refine sum_congr rfl fun i _ => ?_
            rw [map_div₀, div_mul_eq_mul_div]
          _ = 0 := by rw [hz, zero_div]
      have hfrob : R (fun i => b i ^ N) = 0 := by
        have hσ := congrArg σ hb
        have hfix (i : ι) : σ (ρ (v i)) = ρ (v i) := by
          change ρ (v i) ^ Fintype.card E = _
          rw [← map_pow, FiniteField.pow_card]
        unfold R at hσ ⊢
        simp only [map_sum, map_mul, hfix, map_zero] at hσ
        simp only [map_pow]
        exact hσ
      let d : ι → K := fun i => b i ^ N - b i
      have hd : R d = 0 := by
        unfold R d
        simp only [map_sub, sub_mul, sum_sub_distrib]
        exact sub_eq_zero.mpr (hfrob.trans hb.symm)
      have hsmall : ∀ i ∉ s.erase j, d i = 0 := by
        intro i hi
        by_cases hij : i = j
        · subst i; simp [d, hbj]
        have hi' : i ∉ s := fun h' => hi (mem_erase.mpr ⟨hij, h'⟩)
        have hN : N ≠ 0 := Fintype.card_ne_zero
        simp [d, b, hs i hi', hN]
      have hfix := ih (s.erase j) (erase_ssubset hjs) d hsmall hd
      have hc (i : ι) : ∃ c : F, algebraMap F K c = b i := by
        apply hfull
        refine ⟨Polynomial.X ^ N - Polynomial.X,
          Polynomial.X_pow_sub_X_ne_zero Fintype.one_lt_card, ?_⟩
        rw [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_X]
        exact hfix i
      choose c hc using hc
      have hrel : ∑ i, c i • v i = 0 := by
        apply ρ.injective
        rw [map_zero, map_sum]
        change (∑ i, ρ (c i • v i)) = 0
        refine Eq.trans (b := R b) ?_ hb
        refine sum_congr rfl fun i _ => ?_
        rw [map_smul, Algebra.smul_def, ← hc i, ← IsScalarTower.algebraMap_apply F K Ω]
      have hzero := Fintype.linearIndependent_iff.mp hv c hrel j
      have he := hc j
      rw [hzero, map_zero, hbj] at he
      exact (zero_ne_one he).elim
  apply Fintype.linearIndependent_iff.mpr
  intro a ha
  exact haux univ a (by simp) (by simpa only [R, Algebra.smul_def] using ha)

noncomputable def residueCoordinates (b : Module.Basis ι F E) (t : κ → E)
    (i : ι) (s : κ) (k : ι) : F := b.repr (b i * t s) k

/-- 将 K 系数的坐标向量在共同扩域中还原为元素。 -/
noncomputable def evalResidueBasis (ρ : E →ₐ[F] Ω) (b : Module.Basis ι F E)
    (x : ι → K) : Ω := ∑ i, algebraMap K Ω (x i) * ρ (b i)

theorem evalResidueBasis_eq_zero_iff (hfull : FullConstantField F K)
    (ρ : E →ₐ[F] Ω) (b : Module.Basis ι F E) (x : ι → K) :
    evalResidueBasis ρ b x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    apply funext
    exact Fintype.linearIndependent_iff.mp
      (residue_independent_over_functionField hfull ρ b b.linearIndependent) x
      (by simpa only [evalResidueBasis, Algebra.smul_def] using hx)
  · rintro rfl
    simp [evalResidueBasis]

theorem evalResidueBasis_row (ρ : E →ₐ[F] Ω) (b : Module.Basis ι F E)
    (t : κ → E) (u : κ → K) (i : ι) :
    evalResidueBasis ρ b (residuePencil F K u (residueCoordinates b t) i) =
      ρ (b i) * ∑ s, algebraMap K Ω (u s) * ρ (t s) := by
  unfold evalResidueBasis
  simp only [residuePencil, of_apply, map_sum, sum_mul]
  rw [sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = algebraMap K Ω (u s) * ρ (∑ k, b.repr (b i * t s) k • b k) := by
      rw [map_sum, Finset.mul_sum]
      refine sum_congr rfl fun k _ => ?_
      simp only [Algebra.smul_def, map_mul, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply F K Ω]
      unfold residueCoordinates
      ring
    _ = _ := by rw [b.sum_repr, map_mul]; ring

theorem evalResidueBasis_vecMul (ρ : E →ₐ[F] Ω) (b : Module.Basis ι F E)
    (t : κ → E) (u : κ → K) (x : ι → K) :
    evalResidueBasis ρ b (x ᵥ* residuePencil F K u (residueCoordinates b t)) =
      evalResidueBasis ρ b x * ∑ s, algebraMap K Ω (u s) * ρ (t s) := by
  let M := residuePencil F K u (residueCoordinates b t)
  calc
    _ = ∑ i, algebraMap K Ω (x i) * evalResidueBasis ρ b (M i) := by
      unfold evalResidueBasis
      simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, sum_mul, Finset.mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
      exact mul_assoc _ _ _
    _ = _ := by
      unfold M
      simp_rw [evalResidueBasis_row]
      rw [evalResidueBasis, sum_mul]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- 乘子中任一非零的剩余系数，配合 u 的底域线性无关性，保证乘子非零。 -/
theorem residueMultiplier_ne_zero (hfull : FullConstantField F K)
    (ρ : E →ₐ[F] Ω) (b : Module.Basis ι F E) (t : κ → E) (u : κ → K)
    (hu : LinearIndependent F u) (ht : ∃ s, t s ≠ 0) :
    ∑ s, algebraMap K Ω (u s) * ρ (t s) ≠ 0 := by
  let z : ι → K := fun k => ∑ s, b.repr (t s) k • u s
  have hz : evalResidueBasis ρ b z = ∑ s, algebraMap K Ω (u s) * ρ (t s) := by
    unfold evalResidueBasis z
    simp only [map_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    conv_rhs => rw [← b.sum_repr (t s), map_sum, Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply F K Ω]
    ring
  intro he
  have hz0 := (evalResidueBasis_eq_zero_iff hfull ρ b z).mp (hz.trans he)
  obtain ⟨s, hs⟩ := ht
  apply hs
  apply b.repr.injective
  ext k
  rw [map_zero, Finsupp.zero_apply]
  exact Fintype.linearIndependent_iff.mp hu (fun a => b.repr (t a) k) (congrFun hz0 k) s

/-- 实际剩余域的乘法矩阵没有非零左核，故无需把行列式非零作为假设。 -/
theorem det_residuePencil_ne_zero [DecidableEq ι] (hfull : FullConstantField F K)
    (b : Module.Basis ι F E) (t : κ → E) (u : κ → K)
    (hu : LinearIndependent F u) (ht : ∃ s, t s ≠ 0) :
    (residuePencil F K u (residueCoordinates b t)).det ≠ 0 := by
  let ρ : E →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  have hmul := residueMultiplier_ne_zero hfull ρ b t u hu ht
  intro hd
  obtain ⟨x, hx, hxM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have he := evalResidueBasis_vecMul ρ b t u x
  rw [hxM, (evalResidueBasis_eq_zero_iff hfull ρ b 0).mpr rfl] at he
  exact hx ((evalResidueBasis_eq_zero_iff hfull ρ b x).mp
    ((mul_eq_zero.mp he.symm).resolve_right hmul))

section Graph

open FormalDerivative FunctionField
open scoped RatFunc

variable (F K : Type*) [Field F] [Fintype F] [DecidableEq F] [Field K]
  [Algebra F[X] K] [Algebra F⟮X⟯ K] [IsScalarTower F[X] F⟮X⟯ K]
  [FiniteDimensional F⟮X⟯ K] [Algebra.IsSeparable F⟮X⟯ K]
  [Algebra F K] [IsScalarTower F F⟮X⟯ K]

variable {L : Type*} [Field L] [Fintype L] [Algebra F L]

/-- 闭点的乘法坐标：一次同余与完整常数域已经足以排除抵消。 -/
theorem graph_sum_ne_zero_of_residue_coordinates [DecidableEq ι]
    (hfull : FullConstantField F K) (b : Module.Basis ι F L) (t : κ → L)
    (u v : κ → K) (w : ι → K) {A : Place F K →₀ ℤ} {P : Place F K} {Q : ℕ}
    (φ : K →ₐ[F] K) (hφ : ∀ x, φ x = x^Q)
    (hu : ∀ s, u s ∈ trueRiemannRochSpace F K A)
    (hp : truePlaceDegree F K P = (Module.finrank F L : ℤ))
    (hA : trueDegreeOf F K A < (Q : ℤ)) (j : ι) (hj : w j = 1)
    (hlift : ∀ i s, orderAtLeast F K P 1
      ((∑ k, residueCoordinates b t i s k • w k) - w i * v s))
    (hind : LinearIndependent F u) (ht : ∃ s, t s ≠ 0) :
    ∑ s, φ (v s) * u s ≠ 0 := by
  rw [Module.finrank_eq_card_basis b] at hp
  exact sum_ne_zero_of_residuePencil F K u v w (residueCoordinates b t) φ hφ hu hp hA j hj
    hlift (det_residuePencil_ne_zero hfull b t u hind ht)

end Graph

end FormalDerivativeRiemann.GeneralFunctionField
