import FormalDerivativeSzpiro.MarkedSquareCover

/-! At a place off the original marked support, the only new zeros
come from the two extra factors and the prime divisors of two. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero
set_option maxHeartbeats 1200000

variable {K : Type*} [Field K] [NumberField K]

noncomputable def markedFee (P : Place K) (z : K) : ℝ :=
  if P.valuation K z = 1 ∧ P.valuation K (1-z) = 1 then 0 else weight P

theorem markedFee_terms {z : K} (hz : z ≠ 0) (h1 : z ≠ 1) :
    Function.HasFiniteSupport (fun P : Place K => markedFee P z) := by
  have hs : -z+1 ≠ 0 := by rw [add_comm,← sub_eq_add_neg]; exact sub_ne_zero.mpr h1.symm
  simpa only [neg_neg,markedFee] using joint_terms (neg_ne_zero.mpr hz) hs

theorem cover_local (P : Place K) {z : K} (hn : 1-z^2 ≠ 0) (hd : 1+z^2 ≠ 0) :
    markedFee P (squareCover z) ≤ markedFee P z + firstLayer P (1+z)⁻¹ +
      firstLayer P (1+z^2)⁻¹ + firstLayer P (2:K)⁻¹ := by
  let v := P.valuation K
  have hw := weight_nonneg P
  have hplus : 1+z ≠ 0 := by
    intro he
    exact hn (by rw [show 1-z^2 = (1-z)*(1+z) by ring,he,mul_zero])
  have h0 (x : K) (hx : x ≠ 0) (hle : v x ≤ 1) (hnv : ¬ 1 < v x⁻¹) : v x = 1 := by
    rw [map_inv₀,one_lt_inv₀ (zero_lt_iff.mpr (v.ne_zero_iff.mpr hx))] at hnv
    exact le_antisymm hle (le_of_not_gt hnv)
  have hgood (hg : v z = 1 ∧ v (1-z) = 1) (ha : ¬ 1 < v (1+z)⁻¹)
      (hb : ¬ 1 < v (1+z^2)⁻¹) (hc : ¬ 1 < v (2:K)⁻¹) :
      v (squareCover z) = 1 ∧ v (1-squareCover z) = 1 := by
    have hv1 : v 1 ≤ 1 := (map_one _).le
    have hv2 : v (2:K) = 1 := h0 _ (by norm_num)
      (by rw [show (2:K) = 1+1 by norm_num]; exact v.map_add_le hv1 hv1) hc
    have hva := h0 _ hplus (v.map_add_le hv1 hg.1.le) ha
    have hvb := h0 _ hd (v.map_add_le hv1 (by rw [map_pow,hg.1,one_pow])) hb
    have hvn : v (1-z^2) = 1 := by
      rw [show 1-z^2 = (1-z)*(1+z) by ring,map_mul,hg.2,hva,mul_one]
    rw [squareCover_complement hd]
    simp only [squareCover,squareLeg,map_pow,map_div₀,map_mul,hvn,hvb,hv2,hg.1,
      one_mul,div_one,one_pow,and_self]
  have hf (x : K) : 0 ≤ firstLayer P x := by unfold firstLayer; split <;> first | exact hw | exact le_rfl
  have hm : 0 ≤ markedFee P z := by unfold markedFee; split <;> first | exact hw | exact le_rfl
  have ht : markedFee P (squareCover z) ≤ weight P := by
    unfold markedFee
    split <;> first | exact hw | exact le_rfl
  by_cases hg : v z = 1 ∧ v (1-z) = 1
  · by_cases ha : 1 < v (1+z)⁻¹
    · have h : firstLayer P (1+z)⁻¹ = weight P := ite_eq_left ha
      linarith only [ht,hm,h,hf (1+z^2)⁻¹,hf (2:K)⁻¹]
    by_cases hb : 1 < v (1+z^2)⁻¹
    · have h : firstLayer P (1+z^2)⁻¹ = weight P := ite_eq_left hb
      linarith only [ht,hm,h,hf (1+z)⁻¹,hf (2:K)⁻¹]
    by_cases hc : 1 < v (2:K)⁻¹
    · have h : firstLayer P (2:K)⁻¹ = weight P := ite_eq_left hc
      linarith only [ht,hm,h,hf (1+z)⁻¹,hf (1+z^2)⁻¹]
    have h : markedFee P (squareCover z) = 0 := ite_eq_left (hgood hg ha hb hc)
    rw [h]
    exact add_nonneg (add_nonneg (add_nonneg hm (hf _)) (hf _)) (hf _)
  · have h : markedFee P z = weight P := ite_eq_right hg
    linarith only [ht,h,hf (1+z)⁻¹,hf (1+z^2)⁻¹,hf (2:K)⁻¹]

end FormalDerivative.Szpiro.FieldProfile.Line
