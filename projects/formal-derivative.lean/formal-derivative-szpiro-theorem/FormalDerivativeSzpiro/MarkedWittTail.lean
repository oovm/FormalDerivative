import FormalDerivativeSzpiro.MarkedWittDetect

/-! Splitting off the high-degree tail is exact at a node. All
coefficients here may depend on the same curve parameter. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
variable {K : Type*} [Field K] {V : K[X]} {z : K}

theorem contact_tail (P : K[X][X]) (m : ℕ) (hv : eval z V = 0) :
    ∃ H : K[X], eval V P = (∑ i ∈ Finset.range m, P.coeff i * V^i) + H * V^m ∧
      eval z H = eval z (P.coeff m) := by
  let H := ∑ j ∈ Finset.range (P.natDegree+1), P.coeff (m+j) * V^j
  refine ⟨H, ?_, ?_⟩
  · rw [eval_eq_sum_range' (n := m + (P.natDegree+1)) (by omega), Finset.sum_range_add]
    unfold H
    rw [Finset.sum_mul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [pow_add, mul_comm (V^m), mul_assoc]
  · unfold H
    rw [Finset.sum_range_succ', eval_add]
    have ht : eval z (∑ j ∈ Finset.range P.natDegree, P.coeff (m+(j+1)) * V^(j+1)) = 0 := by
      change evalRingHom z (∑ j ∈ Finset.range P.natDegree, P.coeff (m+(j+1)) * V^(j+1)) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun j _ => by
        simp only [coe_evalRingHom, eval_mul, eval_pow, hv, zero_pow (Nat.succ_ne_zero j), mul_zero]
    rw [ht, zero_add, pow_zero, mul_one, Nat.add_zero]

theorem contact_eval_detect {P : K[X][X]} {m r : ℕ} (hm : 0 < m)
    (hv : eval z V = 0) (ha : eval z (P.coeff m) ≠ 0)
    (hb : ∀ i < m, (X - C z)^(r*(m-i)) ∣ P.coeff i)
    (h : (X - C z)^(r*m) ∣ eval V P) :
    (X - C z)^r ∣ V := by
  obtain ⟨H,hH,hz⟩ := contact_tail P m hv
  rw [hH] at h
  exact contact_detect hm (hz.trans_ne ha) P.coeff hb h

end FormalDerivative.Szpiro.FieldProfile.Line
