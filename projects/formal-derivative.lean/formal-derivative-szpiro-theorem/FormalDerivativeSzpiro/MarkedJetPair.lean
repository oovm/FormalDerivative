import FormalDerivativeSzpiro.MarkedJetSystem

/-! Match two weighted columns at every node while normalizing the
second column at a designated target. Keep the full target jet. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField
open scoped Classical

variable {A R J : Type*} [CommRing A] [CommRing R]

def pairJets (f : A →+* R) (d : ℕ) (z x y : J → A) (m : J → ℕ) (t : J) : Prop :=
  ∃ P Q : R[X], P.natDegree ≤ d ∧ Q.natDegree ≤ d ∧
    (∀ j, ∀ k < m j, f (x j) * eval (f (z j)) (hasseDeriv k P) =
      f (y j) * eval (f (z j)) (hasseDeriv k Q)) ∧
    ∀ k < m t, f (y t) * eval (f (z t)) (hasseDeriv k Q) = if k = 0 then 1 else 0

private theorem pair_table (f : A →+* R) (d : ℕ) (z x y : J → A) (m : J → ℕ) (t : J) :
    pairJets f d z x y m t ↔
    jetSolves (I := Fin 2) (J := (Σ j, Fin (m j)) ⊕ Fin (m t)) f d
      (Sum.elim (fun a => z a.1) (fun _ => z t))
      (Sum.elim (fun a => a.2.val) (fun a => a.val))
      (Sum.elim (fun a => ![x a.1,-y a.1]) (fun _ => ![0,y t]))
      (Sum.elim (fun _ => 0) (fun a => if a.val = 0 then 1 else 0)) := by
  constructor
  · rintro ⟨P,Q,hP,hQ,he,ht⟩
    refine ⟨![P,Q], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hP
      · exact hQ
    rintro (⟨j,k⟩|k)
    · simp [Fin.sum_univ_two, he j k.val k.isLt]
    · simp [Fin.sum_univ_two, ht k.val k.isLt, apply_ite f]
  · rintro ⟨F,hF,he⟩
    refine ⟨F 0,F 1,hF 0,hF 1,?_,?_⟩
    · intro j k hk
      have hj := he (.inl ⟨j,⟨k,hk⟩⟩)
      simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using hj
    · intro k hk
      simpa [Fin.sum_univ_two, apply_ite f] using he (.inr ⟨k,hk⟩)

variable {K : Type*} [Field K] [NumberField K] [Fintype J]

theorem pair_jet_lift {d : ℕ} {z x y : J → 𝓞 K} {m : J → ℕ} {t : J}
    (h : ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
      n < p ∧ pairJets red d z x y m t) :
    pairJets (algebraMap (𝓞 K) K) d z x y m t := by
  apply (pair_table _ _ _ _ _ _ _).mpr
  apply jet_lift
  intro n
  obtain ⟨p,hp,red,hn,hs⟩ := h n
  exact ⟨p,hp,red,hn,(pair_table _ _ _ _ _ _ _).mp hs⟩

end FormalDerivative.Szpiro.FieldProfile.Line
