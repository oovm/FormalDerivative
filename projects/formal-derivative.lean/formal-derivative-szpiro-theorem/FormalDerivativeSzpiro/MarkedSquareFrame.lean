import FormalDerivativeSzpiro.MarkedCoverCost

/-! Complementary squares give three square logarithmic coordinates
after a permutation and a single common scaling of the marked line. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 950000

variable {K : Type*} [Field K]

def squareFrame (y : K) : K := y/(1-y)

theorem squareFrame_add {y : K} (h1 : y ≠ 1) :
    squareFrame y + 1 = (1-y)⁻¹ := by
  have hn := sub_ne_zero.mpr h1.symm
  unfold squareFrame
  field_simp
  ring

theorem squareFrame_charts {y a b : K} (h1 : y ≠ 1) (ha : y = a^2) (hb : 1-y = b^2) :
    ∀ i, ∃ x : K, chart (squareFrame y) i = x^2 := by
  have hn := sub_ne_zero.mpr h1.symm
  intro i
  fin_cases i
  · refine ⟨b⁻¹,?_⟩
    change squareFrame y + 1 = _
    rw [squareFrame_add h1,hb,inv_pow]
  · refine ⟨b/a,?_⟩
    change (y/(1-y))⁻¹ = _
    rw [inv_div,hb,ha,div_pow]
  · refine ⟨a,?_⟩
    change squareFrame y / (squareFrame y+1) = _
    rw [squareFrame_add h1,div_inv_eq_mul,squareFrame,div_mul_cancel₀ _ hn,ha]

theorem squareFrame_affine {y : K} (h1 : y ≠ 1) :
    affine (squareFrame y) = (-(1-y)⁻¹) • (affine (-y) ∘ Equiv.swap (1:Fin 3) 2) := by
  have hn := sub_ne_zero.mpr h1.symm
  funext i
  rw [Pi.smul_apply,smul_eq_mul]
  fin_cases i
  · change y/(1-y) = -(1-y)⁻¹ * -y
    field_simp
  · change -(squareFrame y+1) = -(1-y)⁻¹ * 1
    rw [squareFrame_add h1,mul_one]
  · change 1 = -(1-y)⁻¹ * -(-y+1)
    rw [add_comm,← sub_eq_add_neg,neg_mul_neg,inv_mul_cancel₀ hn]

variable [NumberField K]

theorem squareFrame_invariants {y : K} (hy : y ≠ 0) (h1 : y ≠ 1) :
    logHeight (affine (squareFrame y)) = markedHeight y ∧
    joint (-(squareFrame y)) = joint y := by
  have hn := sub_ne_zero.mpr h1.symm
  have hc := neg_ne_zero.mpr (inv_ne_zero hn)
  have ht : squareFrame y ≠ 0 := div_ne_zero hy hn
  have hs : squareFrame y + 1 ≠ 0 := by rw [squareFrame_add h1]; exact inv_ne_zero hn
  have hu : -y+1 ≠ 0 := by rwa [add_comm,← sub_eq_add_neg]
  constructor
  · rw [squareFrame_affine h1,logHeight_smul_eq_logHeight _ hc,logHeight_comp_equiv,markedHeight]
  · have he (t : K) (h : t ≠ 0) (h' : t+1 ≠ 0) :
        joint (-t) = truncated (affine t) := by
      rw [joint_eq h h',scale_jac h h',truncated_scale (mul_ne_zero h h')]
    have hleft := he (-y) (neg_ne_zero.mpr hy) hu
    rw [neg_neg] at hleft
    rw [he _ ht hs,hleft,squareFrame_affine h1,truncated_scale hc]
    let e := Equiv.swap (1:Fin 3) 2
    unfold truncated
    refine finsum_congr fun P => ?_
    have hperm : (∀ i j, P.valuation K ((affine (-y) ∘ e) i) =
        P.valuation K ((affine (-y) ∘ e) j)) ↔
        ∀ i j, P.valuation K (affine (-y) i) = P.valuation K (affine (-y) j) := by
      constructor
      · intro h i j
        simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (e.symm i) (e.symm j)
      · exact fun h i j => h (e i) (e j)
    unfold e at hperm
    simp only [hperm]

end FormalDerivative.Szpiro.FieldProfile.Line
