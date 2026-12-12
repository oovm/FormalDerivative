import FormalDerivativeSzpiro.MarkedWittPairing

/-! A single global decoder may be translated differently at the nodes.
Only an actual difference of probe outputs can witness local detection. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {s : ℕ} {R I J L : Type*} [Fintype I]
variable {a : WittVector p (ZMod p)[X]}

def probeFaceOrders (a : WittVector p (ZMod p)[X]) (c : WittVector p (ZMod p))
    (z : ZMod p) (q m : ℕ) (G : Matrix R I (ZMod p)[X][X])
    (P : L → Matrix I J (ZMod p)) (l₀ : L) : Prop :=
  let U := (a - WittVector.map C c).coeff 0
  let V := (a - WittVector.map C c).coeff 1
  0 < m ∧ (X - C z)^q ∣ U ∧ eval z V = 0 ∧ ∀ l r j,
    let F := probeDiff G (P l₀) (P l) r j
    faceWeight p m F ∧ (X - C z)^(p*q*m) ∣ faceRead F U V

theorem probe_face_test {c : WittVector p (ZMod p)} {z : ZMod p} {q m : ℕ}
    {G : Matrix R I (ZMod p)[X][X]} {P : L → Matrix I J (ZMod p)} {l₀ : L}
    (h : probeFaceOrders a c z q m G P l₀)
    (hne : ¬ ∀ l, pureMatrix m G * P l₀ = pureMatrix m G * P l) :
    wittFaceTest a c z q {F | ∃ l r j, F = probeDiff G (P l₀) (P l) r j} := by
  obtain ⟨hm,hu,hv,ho⟩ := h
  rw [← pure_zero_iff] at hne
  obtain ⟨l,hl⟩ := not_forall.mp hne
  have hex : ∃ r j, pureMatrix m (probeDiff G (P l₀) (P l)) r j ≠ 0 := by
    by_contra! he
    exact hl (Matrix.ext he)
  obtain ⟨r,j,hh⟩ := hex
  exact ⟨hu,hv,_,⟨l,r,j,rfl⟩,m,hm,(ho l r j).1,hh,(ho l r j).2⟩

theorem probe_face_alternative {S : Type*} [CommRing S] (G : Matrix R I S)
    (f g : S →+* (ZMod p)[X][X])
    {c c' : WittVector p (ZMod p)} {z z' : ZMod p} {m n : ℕ}
    {P Q : L → Matrix I J (ZMod p)} {l₀ : L}
    (ha : 0 < (a.coeff 0).natDegree) (hA : (a.coeff 0).natDegree ≤ p^s)
    (hB : (a.coeff 1).natDegree ≤ p*p^s) (hz : z ≠ z')
    (h : probeFaceOrders a c z (p^s) m (G.map f) P l₀)
    (h' : probeFaceOrders a c' z' (p^s) n (G.map g) Q l₀) :
    (∀ l, pureMatrix m (G.map f) * P l₀ = pureMatrix m (G.map f) * P l) ∨
    (∀ l, pureMatrix n (G.map g) * Q l₀ = pureMatrix n (G.map g) * Q l) := by
  by_cases hf : ∀ l, pureMatrix m (G.map f) * P l₀ = pureMatrix m (G.map f) * P l
  · exact Or.inl hf
  right
  by_contra hg
  exact hz (witt_face_unique ha hA hB (probe_face_test h hf) (probe_face_test h' hg))

end FormalDerivative.Szpiro.FieldProfile.Line
