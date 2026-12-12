import FormalDerivativeSzpiro.MarkedAffineHeight

/-! A fixed exceptional equation on the marked line does not consume
any of the slope margin. The radical inequality is still an input. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]
variable [NumberField K]
open Filter
open scoped Polynomial

theorem switch_outside_finite {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    {S : Set K} (hS : S.Finite) {B : ℝ}
    (h : ∀ z : K, z ∉ S → z ≠ 0 → z ≠ 1 →
      (1-δ) * logHeight₁ z ≤ joint z + B) : SwitchBound K δ := by
  by_contra hb
  obtain ⟨t,hr,hh,hbad⟩ := escaping_sequence hδ hb
  have avoid : ∀ᶠ n in atTop, -(t n) ∉ S := by
    filter_upwards [escape_finite hh (hS.image (fun z => -z))] with n hn hm
    exact hn ⟨-t n,hm,neg_neg _⟩
  have large : ∀ᶠ n : ℕ in atTop, B + (1-δ) * archError K < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨n,hout,hbig⟩ := (avoid.and large).exists
  obtain ⟨ht,hs⟩ := hr n
  have h1 : -t n ≠ 1 := by
    intro he
    apply hs
    rw [← he,add_neg_cancel]
  have hj := h _ hout (neg_ne_zero.mpr ht) h1
  rw [logHeight₁_neg,joint_eq ht hs] at hj
  have hc := affine_height ht
  rw [scale_jac ht hs,logHeight_smul_eq_logHeight _ (mul_ne_zero ht hs)] at hc
  have hw := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hd)
  linarith only [hw,hj,hbig,hbad n]

def JointOutside (K : Type*) [Field K] [NumberField K] (δ : ℝ) : Prop :=
  ∃ p : K[X], p ≠ 0 ∧ ∃ B : ℝ, ∀ z : K, p.eval z ≠ 0 → z ≠ 0 → z ≠ 1 →
    (1-δ) * logHeight₁ z ≤ joint z + B

theorem switch_of_joint {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    (h : JointOutside K δ) : SwitchBound K δ := by
  obtain ⟨p,hp,B,h⟩ := h
  refine switch_outside_finite hδ hd p.roots.toFinset.finite_toSet (B := B) ?_
  intro z hz
  exact h z fun he => hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr he))

theorem curves_of_joint (h : ∀ δ : ℝ, 0 < δ → δ < 1 → JointOutside K δ) :
    ∀ L : ℝ, 6 < L → CurveBound K L :=
  curves_of_switch fun δ hδ hd => switch_of_joint hδ.le hd.le (h δ hδ hd)

end FormalDerivative.Szpiro.FieldProfile.Line
