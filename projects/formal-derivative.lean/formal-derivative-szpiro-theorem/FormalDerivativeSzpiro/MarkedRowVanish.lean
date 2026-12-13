import FormalDerivativeSzpiro.MarkedRowJet

/-! All alternatives agree through order m-1. If no order pays for
the local saving, every output vanishes to the full multiplicity. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Height
open scoped Classical WithZero

variable {K I A : Type*} [Field K] [NumberField K] [Fintype I] [Nonempty I] {d m : ℕ}

theorem row_price_or_vanish {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    (z : K) (u : A → I → K) (a₀ : A)
    (hd : ∀ a, (X-C z)^m ∣ ∑ i, (u a i - u a₀ i) • P i)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ v, ∃ a, ∀ i, v (u a i) ≤ Real.exp (f v)) :
    (∃ k < m, (∑ i, u a₀ i * eval z (hasseDeriv k (P i))) ≠ 0 ∧
      -placeSum f ≤ logHeight (rowCoeffs d P) + logHeight (rowTest d k z) +
        (totalWeight K : ℝ) * Real.log (Fintype.card I * ((d:ℝ)+1))) ∨
      ∀ a, (X-C z)^m ∣ ∑ i, u a i • P i := by
  have read (v : I → K) : (X-C z)^m ∣ ∑ i, v i • P i ↔
      ∀ k < m, ∑ i, v i * eval z (hasseDeriv k (P i)) = 0 := by
    rw [X_sub_C_pow_dvd_iff,← taylor_apply,X_pow_dvd_iff]
    simp only [taylor_coeff]
    simp only [map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul]
  have he (k : ℕ) (hk : k < m) (a : A) :
      ∑ i, u a i * eval z (hasseDeriv k (P i)) =
        ∑ i, u a₀ i * eval z (hasseDeriv k (P i)) := by
    have h := (read _).mp (hd a) k hk
    simpa only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using h
  by_cases h : ∃ k < m, (∑ i, u a₀ i * eval z (hasseDeriv k (P i))) ≠ 0
  · obtain ⟨k,hk,hw⟩ := h
    exact Or.inl ⟨k,hk,hw,row_jet_price hP z k u hw (he k hk) hf hu⟩
  · push Not at h
    exact Or.inr fun a => (read _).mpr fun k hk => (he k hk a).trans (h k hk)

end FormalDerivative.Szpiro.FieldProfile.Line
