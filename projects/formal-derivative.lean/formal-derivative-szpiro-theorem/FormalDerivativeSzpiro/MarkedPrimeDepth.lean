import FormalDerivativeSzpiro.MarkedPrimeStep

/-! At a ramified place the only possible cancellation occurs at
the equality of the linear and p-th power orders. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Finset
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

theorem depth_pos_iff (P : Place K) {u : K} (hu : u ≠ 0) :
    0 < ord P u ↔ P.valuation K u < 1 := by
  rw [ord_spec P hu,← WithZero.exp_zero,WithZero.exp_lt_exp]
  omega

private theorem prime_step_le (P : Place K) {p : ℕ} (hp : p.Prime)
    {y : K} (hy : P.valuation K y < 1) :
    P.valuation K ((1+y)^p - 1) ≤
      max (P.valuation K (p:K) * P.valuation K y) ((P.valuation K y)^p) := by
  let v := P.valuation K
  have hsq : (v y)^2 ≤ v y := by
    rw [sq]
    exact mul_le_of_le_one_right zero_le hy.le
  have he : (1+y)^p - 1 = ((1+y)^p - 1 - ((p:K)*y + y^p)) + ((p:K)*y + y^p) :=
    (sub_add_cancel _ _).symm
  rw [he]
  apply v.map_add_le
  · exact (prime_step_remainder P hp hy.le).trans
      ((mul_le_mul_of_nonneg_left hsq zero_le).trans (le_max_left _ _))
  · apply v.map_add_le
    · rw [map_mul]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_right _ _

private theorem exp_depth_max (a b : ℤ) :
    max (WithZero.exp (-a)) (WithZero.exp (-b)) = WithZero.exp (-min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_left (WithZero.exp_le_exp.mpr (neg_le_neg h))]
  · rw [min_eq_right h,max_eq_right (WithZero.exp_le_exp.mpr (neg_le_neg h))]

theorem prime_step_depth (P : Place K) {p : ℕ} (hp : p.Prime)
    {x : K} (h1 : x^p ≠ 1) (ht : 0 < ord P (x-1)) :
    let t := ord P (x-1)
    let e := ord P (p:K)
    let u := ord P (x^p-1)
    min (e+t) ((p:ℤ)*t) ≤ u ∧ (e+t ≠ (p:ℤ)*t → u = min (e+t) ((p:ℤ)*t)) := by
  dsimp only
  have hx : x-1 ≠ 0 := sub_ne_zero.mpr (fun h => h1 (by rw [h,one_pow]))
  have hy := (depth_pos_iff P hx).mp ht
  have hp0 : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hm : P.valuation K (p:K) * P.valuation K (x-1) =
      WithZero.exp (-(ord P (p:K) + ord P (x-1))) := by
    rw [ord_spec P hp0,ord_spec P hx,← WithZero.exp_add,neg_add]
  have hn : P.valuation K (x-1)^p = WithZero.exp (-((p:ℤ)*ord P (x-1))) := by
    rw [← map_pow,ord_spec P (pow_ne_zero p hx),ord_pow P hx]
  have he : (1:K)+(x-1) = x := by ring
  constructor
  · have hl := prime_step_le P hp hy
    rw [he,hm,hn,exp_depth_max,ord_spec P (sub_ne_zero.mpr h1),WithZero.exp_le_exp] at hl
    exact neg_le_neg_iff.mp hl
  · intro h
    have hu := prime_step_linear_or_power P hp hy (by rw [hm,hn,ne_eq,WithZero.exp_inj,neg_inj]; exact h)
    rw [he,hm,hn,exp_depth_max,ord_spec P (sub_ne_zero.mpr h1),WithZero.exp_inj,neg_inj] at hu
    exact hu

end FormalDerivative.Szpiro.FieldProfile.Line
