import FormalDerivativeSzpiro.MarkedPointContact

/-! Contract the whole row at once. The target is fixed while the
difference tests may use arbitrary other nodes and directions. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial
open scoped Classical

variable {A I J B V : Type*} [CommRing A] [Fintype I] [DecidableEq B] [Fintype V]
variable {p s D M d m : ℕ} [Fact p.Prime]

theorem point_row_contract {f : A →+* ZMod p} {z : J → V → ZMod p} {u : J → I → A}
    {t : V → ZMod p} {v : B → I → A} {e : B}
    (hD : D < (d+1)*p^s) (hM : p^s*m + Fintype.card V * (p^s-1) < M)
    (h : pointRow f D M z u t v e) : pointRow f d (m+1) z u t v e := by
  obtain ⟨P,hP,hu,hv⟩ := h
  have hq : 0 < p^s := pow_pos (Fact.out : Nat.Prime p).pos _
  refine ⟨fun i => pointCenter t hq (P i),fun i => point_center_degree t hq hD (hP i),?_,?_⟩
  · intro j
    have hj := point_center_contact t hq hM (hu j)
    simp only [map_sum,← smul_eq_C_mul,map_smul] at hj ⊢
    exact hj
  · simp only [point_center_value]
    exact hv

end FormalDerivative.Szpiro.FieldProfile.Line
