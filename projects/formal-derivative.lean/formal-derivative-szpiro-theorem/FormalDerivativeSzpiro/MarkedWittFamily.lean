import FormalDerivativeSzpiro.MarkedWittFace

/-! The witness may be a different polynomial difference at each node.
The parametrizing curve, its degrees, and the scale remain fixed. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime]
variable {a : WittVector p (ZMod p)[X]} {c : WittVector p (ZMod p)} {z : ZMod p}

/-- A local test from a prescribed collection of translated differences.
Only the first coordinate is required to have full contact initially. -/
def wittFaceTest (a : WittVector p (ZMod p)[X]) (c : WittVector p (ZMod p))
    (z : ZMod p) (q : ℕ) (S : Set (ZMod p)[X][X]) : Prop :=
  let U := (a - WittVector.map C c).coeff 0
  let V := (a - WittVector.map C c).coeff 1
  (X - C z)^q ∣ U ∧ eval z V = 0 ∧
    ∃ F ∈ S, ∃ m : ℕ, 0 < m ∧ faceWeight p m F ∧ eval 0 (F.coeff m) ≠ 0 ∧
      (X - C z)^(p*q*m) ∣ faceRead F U V

theorem witt_face_contact {q : ℕ} {S : Set (ZMod p)[X][X]} (hq : 0 < q)
    (h : wittFaceTest a c z q S) : wittContact a c z q := by
  obtain ⟨hu,hv,F,_,m,hm,hw,ha,he⟩ := h
  exact ⟨hu,(face_contact_iff hm hq hw ha hu hv).mp he⟩

theorem witt_face_cost {J : Type*} [Fintype J] [Nonempty J]
    {centers : J → WittVector p (ZMod p)} {nodes : J → ZMod p}
    {S : J → Set (ZMod p)[X][X]} (hz : Function.Injective nodes)
    (ha : 0 < (a.coeff 0).natDegree) (s : ℕ)
    (h : ∀ j, wittFaceTest a (centers j) (nodes j) (p^s) (S j)) :
    p^s * (Fintype.card J * (p-1) + 1) ≤
      max (p * (a.coeff 0).natDegree) (a.coeff 1).natDegree := by
  exact witt_scale_cost hz ha s fun j =>
    witt_face_contact (pow_pos (Fact.out : Nat.Prime p).pos s) (h j)

theorem witt_face_unique {c' : WittVector p (ZMod p)} {z' : ZMod p}
    {S S' : Set (ZMod p)[X][X]} {s : ℕ}
    (ha : 0 < (a.coeff 0).natDegree) (hA : (a.coeff 0).natDegree ≤ p^s)
    (hB : (a.coeff 1).natDegree ≤ p*p^s)
    (h : wittFaceTest a c z (p^s) S) (h' : wittFaceTest a c' z' (p^s) S') :
    z = z' := by
  by_contra hne
  have hi : Function.Injective ![z,z'] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne hij)
    · exact False.elim (hne hij.symm)
    · rfl
  have hb := witt_face_cost (centers := ![c,c']) (S := ![S,S']) hi ha s
    (by intro j; fin_cases j; exact h; exact h')
  rw [Fintype.card_fin] at hb
  have hu := hb.trans (max_le (Nat.mul_le_mul_left p hA) hB)
  rw [Nat.mul_comm p (p^s)] at hu
  have hp := (Fact.out : Nat.Prime p).one_lt
  exact (Nat.mul_lt_mul_of_pos_left (show p < 2*(p-1)+1 by omega)
    (pow_pos (Fact.out : Nat.Prime p).pos s)).not_ge hu

end FormalDerivative.Szpiro.FieldProfile.Line
