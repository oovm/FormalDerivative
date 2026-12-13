import FormalDerivativeSzpiro.MarkedPrefixRows
import FormalDerivativeSzpiro.MarkedMinorPrefix

/-! The rows added at a node are precisely the changes of the output
rows, indexed by a candidate and by a mixed reading. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial
open scoped Classical

variable {K V I A B : Type*} [Field K] [Finite V] {n d m : ℕ}

noncomputable def nodeJets (d m : ℕ) (z : V → K) (u : A → B → I → K) (a₀ : A) :
    Set (MinorSlots V I (d+m) → K) :=
  Set.range fun p : A × MinorBlock V B m =>
    minorJet (d+m) z (u p.1 p.2.1 - u a₀ p.2.1) p.2.2.val

theorem node_jet_change (z : V → K) (u : A → B → I → K) (a₀ a : A)
    (b : MinorBlock V B m) :
    minorOut d m z (u a) b - minorOut d m z (u a₀) b ∈ nodeJets d m z u a₀ := by
  refine ⟨(a,b),?_⟩
  funext i
  simp only [minorOut,minorJet,Pi.sub_apply,sub_mul]

noncomputable def prefixJets (d m : ℕ) (z : Fin n → V → K) (u : Fin n → A → B → I → K) (a₀ : A)
    (k : ℕ) : Set (MinorSlots V I (d+m) → K) :=
  {x | ∃ t : Fin n, t.val < k ∧ x ∈ nodeJets d m (z t) (u t) a₀}

variable {z : Fin n → V → K} {u : Fin n → A → B → I → K} {a₀ : A}

theorem prefix_jets_step (t : Fin n) :
    prefixJets d m z u a₀ (t.val+1) =
      prefixJets d m z u a₀ t.val ∪ nodeJets d m (z t) (u t) a₀ := by
  ext x
  constructor
  · rintro ⟨j,hj,hx⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · exact Or.inl ⟨j,h,hx⟩
    · exact Or.inr (Fin.ext h ▸ hx)
  · rintro (⟨j,hj,hx⟩|hx)
    · exact ⟨j,Nat.lt_succ_of_lt hj,hx⟩
    · exact ⟨t,Nat.lt_succ_self _,hx⟩

theorem prefix_jets_finite [Finite A] [Finite B] (k : ℕ) :
    (prefixJets d m z u a₀ k).Finite := by
  refine (Set.finite_iUnion (fun t : Fin n =>
    show (nodeJets d m (z t) (u t) a₀).Finite from Set.finite_range _)).subset ?_
  rintro x ⟨t,_,hx⟩
  exact Set.mem_iUnion.mpr ⟨t,hx⟩

theorem prefix_jet_zero [Fintype I] [DecidableEq B]
    {P : Fin n → B → I → MvPolynomial V K} (hP : pointPrefix d m z u a₀ P)
    (t : Fin n) (b : MinorBlock V B m) {x : MinorSlots V I (d+m) → K}
    (hx : x ∈ prefixJets d m z u a₀ (t.val+1)) :
    minorFrame d m (z t) (P t) b x = 0 := by
  obtain ⟨j,hj,⟨a,c⟩,rfl⟩ := hx
  exact minor_frame_zero (hP.1 t)
    (fun e => hP.2.2 t j (Nat.le_of_lt_succ hj) e c.1 a) b
    ((point_index_mem _).mp c.2.property)

end FormalDerivative.Szpiro.FieldProfile.Line
