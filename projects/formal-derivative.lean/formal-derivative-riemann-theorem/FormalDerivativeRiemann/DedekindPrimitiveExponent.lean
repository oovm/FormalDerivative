import FormalDerivativeRiemann.DedekindResidueRoots
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# 满次数整元的幂基子环在完整整数环中指数有限
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [NumberField K]

theorem primitive_exponent_pos (θ : 𝓞 K)
    (hd : (minpoly ℤ θ).natDegree = Module.finrank ℚ K) : 0 < θ.exponent := by
  let M := (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule
  have hr : Module.finrank ℤ M = Module.finrank ℤ (𝓞 K) := by
    change Module.finrank ℤ (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) = _
    rw [(Algebra.adjoin.powerBasis' θ.isIntegral).finrank,
      Algebra.adjoin.powerBasis'_dim, hd, NumberField.RingOfIntegers.rank]
  let _ := Submodule.finiteQuotientOfFreeOfRankEq M hr
  let _ := Fintype.ofFinite (𝓞 K ⧸ M)
  let d := Fintype.card (𝓞 K ⧸ M)
  have he : (d : 𝓞 K) ∈ conductor ℤ θ := by
    rw [mem_conductor_iff]
    intro x
    rw [← nsmul_eq_mul]
    change d • x ∈ M
    apply (Submodule.Quotient.mk_eq_zero M).mp
    change M.mkQ (d • x) = 0
    rw [map_nsmul]
    exact card_nsmul_eq_zero
  rw [NumberField.RingOfIntegers.exponent_eq_sInf]
  have hn : {m : ℕ | 0 < m ∧ (m : 𝓞 K) ∈ conductor ℤ θ}.Nonempty :=
    ⟨d,Fintype.card_pos,he⟩
  exact (Nat.sInf_mem hn).1

end FormalDerivativeRiemann.Dedekind
