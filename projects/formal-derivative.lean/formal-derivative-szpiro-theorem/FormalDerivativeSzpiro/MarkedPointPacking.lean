import FormalDerivativeSzpiro.MarkedPointDiagonal

/-! Each channel at each target consumes a full block of local
monomials. The count uses total degree on both sides. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial Finset
open scoped Classical

variable {V K I B : Type*} [Finite V] [Field K] [Fintype I] [Fintype B] [DecidableEq B]
variable {n d m : ℕ}

theorem point_packing_bound (z : Fin n → V → K)
    (u : Fin n → B → I → K) (P : Fin n → B → I → MvPolynomial V K)
    (hd : ∀ j c i, slotCap (fun _ => 1) d (P j c i))
    (ht : ∀ j c b, ∑ i, u j b i * eval (z j) (P j c i) = if c = b then 1 else 0)
    (hv : ∀ j t, j < t → ∀ c b, (∑ i, C (u t b i) * P j c i) ∈
      (RingHom.ker (eval (z t))) ^ m) :
    n * ((pointIndices V m).card * Fintype.card B) ≤
      Fintype.card I * (pointIndices V (d+m)).card := by
  let U := Fin n × ↥(pointIndices V m) × B
  let rank (r : U) := r.1.val*m + (m-1-r.2.1.val.degree)
  let F (r : U) (i : I) := pointFactor (z r.1) r.2.1.val * P r.1 r.2.2 i
  have small (a : ↥(pointIndices V m)) : a.val.degree < m := (point_index_mem _).mp a.property
  have hF (r : U) (i : I) : ∀ a ∈ (F r i).support, a.degree < d+m :=
    point_factor_degree (hd _ _ i) _ (small r.2.1)
  let read (r : U) := pointReader (d+m) (z r.1) (u r.1 r.2.2) r.2.1.val
  have hone (r : U) : read r (pointTable (d+m) (F r)) = 1 := by
    exact (point_reader_factor _ _ _ _ _ le_rfl (hF r)).trans
      ((ite_eq_left rfl).trans ((ht _ _ _).trans (ite_eq_left rfl)))
  have hzero (r s : U) (hne : r ≠ s) (hle : rank s ≤ rank r) :
      read r (pointTable (d+m) (F s)) = 0 := by
    rcases r with ⟨j,a,b⟩
    rcases s with ⟨t,l,c⟩
    change t.val*m + (m-1-l.val.degree) ≤ j.val*m + (m-1-a.val.degree) at hle
    have ha := small a
    have hl := small l
    rcases lt_trichotomy t j with h|rfl|h
    · apply point_reader_zero (hF _) ha
      change (∑ i, C (u j b i) * (pointFactor (z t) l.val * P t c i)) ∈ _
      simp_rw [mul_left_comm (C (u j b _)) (pointFactor (z t) l.val)]
      rw [← mul_sum]
      exact Ideal.mul_mem_left _ _ (hv t j h c b)
    · have hab : a.val.degree ≤ l.val.degree := by omega
      refine (point_reader_factor _ _ _ _ _ hab (hF (t,l,c))).trans ?_
      by_cases he : a.val = l.val
      · have eq := Subtype.ext he
        have hcb : c ≠ b := fun e => hne (by rw [eq,e])
        rw [ite_eq_left he,ht,ite_eq_right hcb]
      · exact ite_eq_right he
    · have hx := Nat.mul_le_mul_right m (show j.val+1 ≤ t.val from h)
      rw [Nat.add_mul,one_mul] at hx
      omega
  have h := row_triangular_bound rank (fun r => pointTable (d+m) (F r)) read hone hzero
  simpa only [U,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using h

end FormalDerivative.Szpiro.FieldProfile.Line
