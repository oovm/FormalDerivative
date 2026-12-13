import FormalDerivativeSzpiro.MarkedPointTest
import FormalDerivativeSzpiro.MarkedJetSystem

/-! One integral matrix contains all mixed coefficient tests. Only the
solution row may vary with the prime. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField
open scoped Classical

variable {A K I J V : Type*} [CommRing A] [Field K] [Fintype I] [Finite V]

def pointSolves (f : A →+* K) (d : ℕ) (z : J → V → A) (k : J → V →₀ ℕ)
    (w : J → I → A) (b : J → A) : Prop :=
  ∃ P : I → MvPolynomial V K, (∀ i, slotCap (fun _ => 1) d (P i)) ∧
    ∀ j, ∑ i, f (w j i) * (pointTranslate (f ∘ z j) (P i)).coeff (k j) = f (b j)

noncomputable def pointSystem (d : ℕ) (z : J → V → A) (k : J → V →₀ ℕ) (w : J → I → A) :
    Matrix (I × ↥(pointIndices V (d+1))) J A :=
  Matrix.of fun r j => w j r.1 * pointTest (z j) (k j) r.2.val

theorem point_system_read (f : A →+* K) (d : ℕ) (z : J → V → A) (k : J → V →₀ ℕ)
    (w : J → I → A) (G : Matrix Unit (I × ↥(pointIndices V (d+1))) K) (j : J) :
    (G * (pointSystem d z k w).map f) () j =
      ∑ i, f (w j i) * (pointTranslate (f ∘ z j)
        (pointExpand (d+1) (fun a => G () (i,a)))).coeff (k j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [point_expand_read,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.map_apply,pointSystem,Matrix.of_apply,map_mul]
  ring

variable [NumberField K] [Fintype J]

theorem point_system_lift {d : ℕ} {z : J → V → 𝓞 K} {k : J → V →₀ ℕ}
    {w : J → I → 𝓞 K} {b : J → 𝓞 K}
    (h : ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (f : 𝓞 K →+* ZMod p),
      n < p ∧ pointSolves f d z k w b) :
    pointSolves (algebraMap (𝓞 K) K) d z k w b := by
  let B : Matrix Unit J (𝓞 K) := Matrix.of fun _ j => b j
  have ho : factorsOften (pointSystem d z k w) B := by
    intro n
    obtain ⟨p,hp,f,hbig,P,hP,he⟩ := h n
    let G : Matrix Unit (I × ↥(pointIndices V (d+1))) (ZMod p) :=
      Matrix.of fun _ r => (P r.1).coeff r.2.val
    refine ⟨p,hp,f,G,hbig,?_⟩
    ext r j
    cases r
    rw [point_system_read]
    have hc (i : I) : pointExpand (d+1) (fun a => G () (i,a)) = P i := by
      change pointExpand (d+1) (fun a => (P i).coeff a.val) = P i
      refine point_table_expand (P := P i) (D := d+1) ?_
      intro a ha
      apply Nat.lt_succ_of_le
      simpa only [slotCost,one_mul,Finsupp.degree_apply] using hP i a ha
    simp_rw [hc]
    exact he j
  obtain ⟨G,hG⟩ := factor_over_field ho
  refine ⟨fun i => pointExpand (d+1) (fun a => G () (i,a)),fun _ => point_expand_cap _,?_⟩
  intro j
  exact (point_system_read (algebraMap (𝓞 K) K) d z k w G j).symm.trans
    (congrArg (fun M : Matrix Unit J K => M () j) hG)

end FormalDerivative.Szpiro.FieldProfile.Line
