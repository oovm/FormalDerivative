import FormalDerivativeRiemann.DedekindInverseCenterAsymptotic

/-!
# 有理数域的基准误差：从一次代表回到真正的阶乘
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem monic_linear_translate {P : ℤ[X]} (hm : P.Monic) (hd : P.natDegree = 1) :
    taylor (1 - P.coeff 0) P = X + 1 := by
  have he : P = X + C (P.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · have h := P.coeff_natDegree
      rw [hd,hm.leadingCoeff] at h
      rw [coeff_add,coeff_C,coeff_X]
      simpa using h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n+2)]
      rw [coeff_add,coeff_C,coeff_X]
      simp
  rw [taylor_apply,show P.comp (X+C (1-P.coeff 0)) =
    (X + C (P.coeff 0)).comp (X+C (1-P.coeff 0)) from
    congrArg (fun Q : ℤ[X] => Q.comp (X+C (1-P.coeff 0))) he]
  simp only [add_comp,X_comp,C_comp,map_sub,map_one]
  ring

theorem factorialWindow_inverse_center {A : ℝ} (hA : 0 < A) :
    ∀ᶠ c : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      |factorialWindow c n - gainScale c 0 n| ≤ gainScale c (A/c) n := by
  obtain ⟨P,hm,hi,hd,hw,_⟩ := exists_fixed_polynomial_criterion ℚ
  have he := monic_linear_translate hm (by simpa using hd)
  let a := 1 - P.coeff 0
  have hm' : (taylor a P).Monic := (leadingCoeff_taylor a P).trans hm
  have hi' : Irreducible (taylor a P) := hi.map (taylorEquiv a)
  have hv := valuationWindow_inverse_center ℚ hm' hi'
    (fun c hc => by simpa only [polynomialWindow_taylor] using hw c hc) hA
  simpa only [a,he,valuationWindow_linear] using hv

end FormalDerivativeRiemann.Dedekind
