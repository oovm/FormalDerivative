module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic

public section

/-! Separate distinct complex exponents on any real interval starting at zero and delete one by a translation difference. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped Classical

theorem exp_separate_short {z w : ℂ} (hne : z ≠ w) {L : ℝ} (hL : 0 < L) :
    ∃ t ∈ Set.Icc (0:ℝ) L, Complex.exp (z*t) ≠ Complex.exp (w*t) := by
  by_contra! h
  have hd (a : ℂ) : HasDerivWithinAt (fun t : ℝ => Complex.exp (a*t)) a (Set.Icc 0 L) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul a).cexp.hasDerivWithinAt
      (s := Set.Icc 0 L))
  have hw : HasDerivWithinAt (fun t : ℝ => Complex.exp (z*t)) w (Set.Icc 0 L) 0 :=
    (hd w).congr h (by simp)
  have hu := uniqueDiffOn_Icc hL (0:ℝ) (Set.left_mem_Icc.mpr hL.le)
  exact hne (((hd z).derivWithin hu).symm.trans (hw.derivWithin hu))

@[expose] noncomputable def expReadout (S : Finset ℂ) (A : ℂ → ℂ) (t : ℝ) : ℂ :=
  ∑ z ∈ S, A z * Complex.exp (z*t)

theorem expReadout_delete {S : Finset ℂ} {p : ℂ} (hp : p ∉ S)
    (A : ℂ → ℂ) (t d : ℝ) :
    expReadout S (fun z => A z * (Complex.exp (z*d) - Complex.exp (p*d))) t =
      expReadout (insert p S) A (t+d) - Complex.exp (p*d) * expReadout (insert p S) A t := by
  simp only [expReadout,Finset.sum_insert hp,Complex.ofReal_add,mul_add,Complex.exp_add,
    Finset.mul_sum]
  rw [show A p * (Complex.exp (p*t) * Complex.exp (p*d)) =
    Complex.exp (p*d) * (A p * Complex.exp (p*t)) by ring,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end FormalDerivativeElementary
