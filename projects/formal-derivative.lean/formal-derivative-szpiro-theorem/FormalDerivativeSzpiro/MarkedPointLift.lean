import FormalDerivativeSzpiro.MarkedPointSystem
import FormalDerivativeSzpiro.MarkedPointContract

/-! Target entries and homogeneous contacts belong to one finite
system over the original ring of integers. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField
open scoped Classical

variable {A K I J B V : Type*} [CommRing A] [Field K] [Fintype I] [DecidableEq B] [Finite V]
variable {d m : ℕ} {z : J → V → A} {u : J → I → A} {t : V → A} {v : B → I → A} {e : B}

theorem point_row_table (f : A →+* K) :
    pointRow f d m (fun j => f ∘ z j) u (f ∘ t) v e ↔
    pointSolves (J := B ⊕ (J × ↥(pointIndices V m))) f d
      (Sum.elim (fun _ => t) (fun r => z r.1))
      (Sum.elim (fun _ => 0) (fun r => r.2.val))
      (Sum.elim v (fun r => u r.1))
      (Sum.elim (fun b => if e = b then 1 else 0) (fun _ => 0)) := by
  have read (P : I → MvPolynomial V K) (j : J) :
      (∑ i, C (f (u j i)) * P i) ∈ (RingHom.ker (eval (f ∘ z j))) ^ m ↔
      ∀ a : ↥(pointIndices V m), ∑ i, f (u j i) *
        (pointTranslate (f ∘ z j) (P i)).coeff a.val = 0 := by
    rw [point_order_iff]
    have he (a : V →₀ ℕ) :
        (pointTranslate (f ∘ z j) (∑ i, C (f (u j i)) * P i)).coeff a =
          ∑ i, f (u j i) * (pointTranslate (f ∘ z j) (P i)).coeff a := by
      simp only [pointTranslate,map_sum,map_mul,eval₂Hom_C,coeff_sum,coeff_C_mul]
    constructor
    · intro h a
      rw [← he]
      exact notMem_support_iff.mp (fun hmem =>
        ((point_index_mem _).mp a.property).not_ge (h _ hmem))
    · intro h a ha
      by_contra! hlt
      apply mem_support_iff.mp ha
      rw [he]
      exact h ⟨a,(point_index_mem _).mpr hlt⟩
  constructor
  · rintro ⟨P,hP,hu,hv⟩
    refine ⟨P,hP,?_⟩
    rintro (b|⟨j,a⟩)
    · simpa [point_translate_value,apply_ite f] using hv b
    · simpa using (read P j).mp (hu j) a
  · rintro ⟨P,hP,he⟩
    refine ⟨P,hP,fun j => (read P j).mpr (fun a => ?_),?_⟩
    · simpa using he (.inr (j,a))
    · intro b
      simpa [point_translate_value,apply_ite f] using he (.inl b)

theorem point_row_lift [NumberField K] [Fintype J] [Fintype B]
    {z : J → V → 𝓞 K} {u : J → I → 𝓞 K} {t : V → 𝓞 K} {v : B → I → 𝓞 K}
    (h : ∀ N : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (f : 𝓞 K →+* ZMod p),
      N < p ∧ pointRow f d m (fun j => f ∘ z j) u (f ∘ t) v e) :
    let f := algebraMap (𝓞 K) K
    pointRow f d m (fun j => f ∘ z j) u (f ∘ t) v e := by
  apply (point_row_table _).mpr
  apply point_system_lift
  intro N
  obtain ⟨p,hp,f,hn,hs⟩ := h N
  exact ⟨p,hp,f,hn,(point_row_table _).mp hs⟩

end FormalDerivative.Szpiro.FieldProfile.Line
