import FormalDerivativeSzpiro.MarkedMinorJet
import FormalDerivativeSzpiro.MarkedPointDiagonal

/-! An identity row at one point separates a full block of mixed tests
modulo every difference on which that row has sufficient contact. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {K V I B : Type*} [Field K] [Finite V] [Fintype I] [DecidableEq B] {d m : ℕ}

abbrev MinorBlock (V B : Type*) [Finite V] (m : ℕ) := B × ↥(pointIndices V m)

noncomputable def minorFrame (d m : ℕ) (z : V → K) (P : B → I → MvPolynomial V K)
    (b : MinorBlock V B m) :=
  minorRead (d+m) (fun i => pointFactor z b.2.val * P b.1 i)

noncomputable def minorOut (d m : ℕ) (z : V → K) (u : B → I → K)
    (b : MinorBlock V B m) := minorJet (d+m) z (u b.1) b.2.val

theorem minor_frame_entry {z : V → K} {P : B → I → MvPolynomial V K} {u : B → I → K}
    (hd : ∀ b i, slotCap (fun _ => 1) d (P b i))
    (ht : ∀ b c, ∑ i, u c i * eval z (P b i) = if b = c then 1 else 0)
    (b c : MinorBlock V B m) (hle : c.2.val.degree ≤ b.2.val.degree) :
    minorFrame d m z P b (minorOut d m z u c) = if b = c then 1 else 0 := by
  have hP := fun i => point_factor_degree (hd b.1 i) z ((point_index_mem _).mp b.2.property)
  unfold minorFrame minorOut
  rw [minor_jet_pair hP,← point_reader_eval hP,point_reader_factor _ _ _ _ _ hle hP,ht]
  by_cases he : c.2.val = b.2.val
  · have he' : b.2 = c.2 := Subtype.ext he.symm
    simp [he,Prod.ext_iff,he']
  · have hne : b ≠ c := fun h => he (by rw [h])
    rw [ite_eq_right he,ite_eq_right hne]

theorem minor_frame_zero {z t : V → K} {P : B → I → MvPolynomial V K} {u : I → K}
    (hd : ∀ b i, slotCap (fun _ => 1) d (P b i))
    (hv : ∀ b, (∑ i, C (u i) * P b i) ∈ (RingHom.ker (eval t)) ^ m)
    (b : MinorBlock V B m) {k : V →₀ ℕ} (hk : k.degree < m) :
    minorFrame d m z P b (minorJet (d+m) t u k) = 0 := by
  have hP := fun i => point_factor_degree (hd b.1 i) z ((point_index_mem _).mp b.2.property)
  apply minor_jet_zero hP hk
  simp_rw [mul_left_comm (C (u _)) (pointFactor z b.2.val)]
  rw [← mul_sum]
  exact Ideal.mul_mem_left _ _ (hv b.1)

end FormalDerivative.Szpiro.FieldProfile.Line
