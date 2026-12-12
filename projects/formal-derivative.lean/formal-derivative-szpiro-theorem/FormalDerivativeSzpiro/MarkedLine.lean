import FormalDerivativeSzpiro.MarkedTriple
import FormalDerivative.Algebra.FunctionFieldWronskian

/-! Logarithmic derivatives on the three-punctured line. The derivative
acts on the parameter before the rational expressions are specialized. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

def chart (t : K) : Fin 3 → K := ![t+1, t⁻¹, t/(t+1)]

def jac (t : K) : Fin 3 → K := ![1/(t+1), -(1/t), 1/(t*(t+1))]

theorem regular {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (i : Fin 3) :
    chart t i ≠ 0 ∧ jac t i ≠ 0 := by
  fin_cases i
  · exact ⟨hs,div_ne_zero one_ne_zero hs⟩
  · exact ⟨inv_ne_zero ht,neg_ne_zero.mpr (div_ne_zero one_ne_zero ht)⟩
  · exact ⟨div_ne_zero ht hs,div_ne_zero one_ne_zero (mul_ne_zero ht hs)⟩

theorem dlog_chart (D : K → K) (hD : IsDerivation D)
    {t : K} (ht : t ≠ 0) (hs : t+1 ≠ 0) (i : Fin 3) :
    D (chart t i) / chart t i = D t * jac t i := by
  have hadd : D (t+1) = D t := by rw [hD.map_add,hD.map_one,add_zero]
  fin_cases i
  · change D (t+1) / (t+1) = D t * (1/(t+1))
    rw [hadd,mul_one_div]
  · change D t⁻¹ / t⁻¹ = D t * -(1/t)
    rw [IsDerivation.map_inv' D hD ht]
    field_simp
    <;> ring
  · change D (t/(t+1)) / (t/(t+1)) = D t * (1/(t*(t+1)))
    rw [div_eq_mul_inv t, hD.map_mul,IsDerivation.map_inv' D hD hs,hadd]
    field_simp
    <;> ring

theorem recover {a : Fin 3 → K} (ha : ∑ i, a i = 0) (hn : ∀ i, a i ≠ 0) :
    ∃ t c : K, t ≠ 0 ∧ t+1 ≠ 0 ∧ c ≠ 0 ∧ a = c • jac t := by
  rw [Fin.sum_univ_three] at ha
  let t := a 0 / a 2
  have ht : t ≠ 0 := div_ne_zero (hn 0) (hn 2)
  have he : t * a 2 = a 0 := div_mul_cancel₀ _ (hn 2)
  have he' : (t+1)*a 2 = -a 1 := by rw [add_mul,one_mul,he]; linear_combination ha
  have hs := left_ne_zero_of_mul (he'.symm ▸ neg_ne_zero.mpr (hn 1) :
    (t+1)*a 2 ≠ 0)
  refine ⟨t,t*(t+1)*a 2,ht,hs,mul_ne_zero (mul_ne_zero ht hs) (hn 2),?_⟩
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change a 0 = t*(t+1)*a 2*(1/(t+1))
    rw [← he]
    field_simp
  · change a 1 = t*(t+1)*a 2 * -(1/t)
    rw [show a 1 = -((t+1)*a 2) by rw [he',neg_neg]]
    field_simp
  · change a 2 = t*(t+1)*a 2 * (1/(t*(t+1)))
    field_simp

end FormalDerivative.Szpiro.FieldProfile.Line
