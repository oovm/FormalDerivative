import FormalDerivativeSzpiro.MarkedJetDensity
import Mathlib.Algebra.MvPolynomial.Eval

/-! Read a weighted jet along a curve. A monomial of slot weight w
and ordinary order e can lose w-e units of contact under this reading. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Finset
open scoped Classical

variable {I K : Type*} [Field K]

def slotCost (w : I → ℕ) (a : I →₀ ℕ) : ℕ := ∑ i ∈ a.support, w i * a i

def slotCap {A : Type*} [CommSemiring A] (w : I → ℕ) (D : ℕ) (F : MvPolynomial I A) : Prop :=
  ∀ a ∈ F.support, slotCost w a ≤ D

def slotHigh (w : I → ℕ) (R : ℕ) (F : MvPolynomial I K) : Prop :=
  ∀ a ∈ F.support, R < slotCost w a

/-- Only terms short enough to affect contact through R-L need a bound. -/
def slotLossCap (w : I → ℕ) (R L : ℕ) (F : MvPolynomial I K) : Prop :=
  ∀ a ∈ F.support, (∑ i ∈ a.support, a i) + L ≤ R → slotCost (fun i => w i - 1) a ≤ L

theorem slot_curve_degree {w : I → ℕ} {D : ℕ} {F : MvPolynomial I K}
    (hF : slotCap w D F) {g : I → K[X]} (hg : ∀ i, (g i).natDegree ≤ w i) :
    (MvPolynomial.eval₂Hom C g F).natDegree ≤ D := by
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine le_trans (sum_le_sum ?_) (hF a ha)
  intro i _
  rw [natDegree_pow,Nat.mul_comm]
  exact Nat.mul_le_mul_right _ (hg i)

theorem slot_curve_contact {w : I → ℕ} {R L m : ℕ} {F : MvPolynomial I K}
    (hw : ∀ i, 1 ≤ w i) (hF : slotHigh w R F)
    (hl : slotLossCap w R L F) (hm : L + m ≤ R+1)
    {g : I → K[X]} {z : K} (hg : ∀ i, eval z (g i) = 0) :
    (X-C z)^m ∣ MvPolynomial.eval₂Hom C g F := by
  rw [MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq]
  apply dvd_sum
  intro a ha
  have he : slotCost w a = slotCost (fun i => w i - 1) a + ∑ i ∈ a.support, a i := by
    unfold slotCost
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [show (w i - 1)*a i + a i = (w i - 1 + 1)*a i by ring,Nat.sub_add_cancel (hw i)]
  have hh := hF a ha
  have hle : m ≤ ∑ i ∈ a.support, a i := by
    by_contra! hshort
    have hb := hl a ha (by omega)
    omega
  apply dvd_mul_of_dvd_right
  apply (pow_dvd_pow (X-C z) hle).trans
  rw [← prod_pow_eq_pow_sum]
  exact prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr (hg i)) _

end FormalDerivative.Szpiro.FieldProfile.Line
