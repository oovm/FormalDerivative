import FormalDerivativeSchanuel.GraphEnergySchanuel
import Mathlib.Analysis.Complex.Trigonometric

/-! Nonreal examples at every parameter in an open interval. The
algebraicity of the joint energy does not force an algebraic input. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex

theorem transcendental_of_energy {z : ℂ} (hr : z.re ≠ 0)
    (he : IsAlgebraic ℚ ((normSq z + normSq (exp z) : ℝ) : ℂ)) :
    Transcendental ℚ z := by
  intro hz
  have hc : IsAlgebraic ℚ (conj z) := hz.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have hn : z + conj z ≠ 0 := by rw [add_conj]; exact_mod_cast mul_ne_zero (by norm_num) hr
  apply nonzero_graph_not_algebraic hn (hz.add hc)
  rw [exp_add,exp_conj,mul_conj]
  rw [ofReal_add] at he
  have h := he.sub (hz.mul hc)
  rwa [mul_conj,add_sub_cancel_left] at h

noncomputable def energyArc (t : ℝ) : ℂ :=
  ⟨t, Real.sqrt (2 - t^2 - Real.exp t ^ 2)⟩

theorem energyArc_spec {t : ℝ} (hl : -1 < t) (hu : t < 0) :
    (energyArc t).re = t ∧ 0 < (energyArc t).im ∧
    normSq (energyArc t) + normSq (exp (energyArc t)) = 2 := by
  have h := Real.exp_lt_one_iff.mpr hu
  have hp := Real.exp_pos t
  have hs : 0 < 2 - t^2 - Real.exp t ^ 2 := by nlinarith
  refine ⟨rfl,Real.sqrt_pos.mpr hs,?_⟩
  rw [normSq_apply,normSq_eq_norm_sq,norm_exp]
  change t*t + Real.sqrt _ * Real.sqrt _ + Real.exp t ^ 2 = 2
  rw [Real.mul_self_sqrt hs.le]
  ring

theorem energyArc_independent {n : ℕ} {a : Fin n → ℂ}
    (ha : ∀ i, IsAlgebraic ℚ (a i)) (hi : LinearIndependent ℚ a)
    {t : ℝ} (hl : -1 < t) (hu : t < 0) :
    LinearIndependent ℚ (Fin.cons (energyArc t) a) := by
  obtain ⟨hr,_,he⟩ := energyArc_spec hl hu
  have hz : Transcendental ℚ (energyArc t) := by
    apply transcendental_of_energy (hr.trans_ne hu.ne)
    rw [he,ofReal_ofNat]
    rw [show (2:ℂ) = 1 + 1 by norm_num]
    exact isAlgebraic_one.add isAlgebraic_one
  apply hi.finCons
  have hsub : Submodule.span ℚ (Set.range a) ≤
      (Subalgebra.algebraicClosure ℚ ℂ).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (Subalgebra.mem_algebraicClosure ℚ ℂ).mpr (ha i)
  exact fun h => hz ((Subalgebra.mem_algebraicClosure ℚ ℂ).mp (hsub h))

end FormalDerivativeSchanuel.GraphHermitian
