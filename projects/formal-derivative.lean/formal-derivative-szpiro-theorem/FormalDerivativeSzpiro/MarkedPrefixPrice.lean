import FormalDerivativeSzpiro.MarkedPrefixHeight

/-! All ranks and bounds are computed from one fixed list of nodes
and columns. The auxiliary characteristic-zero solution is only a witness. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Module Submodule MvPolynomial
open scoped Classical WithZero

variable {K V I A B : Type*} [Field K] [NumberField K] [Finite V] [Fintype I]
variable [Nonempty I] [Fintype A] [Fintype B] [DecidableEq B] {n d m : ℕ}

noncomputable def prefixRank (d m : ℕ) (z : Fin n → V → K)
    (u : Fin n → A → B → I → K) (a₀ : A) (k : ℕ) : ℕ :=
  finrank K (span K (prefixJets d m z u a₀ k))

noncomputable def jetCharge (K : Type*) [Field K] [NumberField K] (D : ℕ) (E : ℝ) : ℝ :=
  totalWeight K * (D * (Real.log 2 + E))

theorem prefix_price {z : Fin n → V → 𝓞 K} {u : Fin n → A → B → I → K} {a₀ : A}
    {P : Fin n → B → I → MvPolynomial V K}
    (hP : pointPrefix d (m+1) (fun j i => (z j i : K)) u a₀ P)
    {E H : Fin n → ℝ} (hE : ∀ j, 0 ≤ E j)
    (hz : ∀ j (v : InfinitePlace K) i, v (z j i : K) ≤ Real.exp (E j))
    (hH : ∀ j a b, logHeight (u j a b - u j a₀ b) ≤ H j)
    (t : Fin n) {L : ℝ} (hL : ∀ j, j < t → H j + jetCharge K (d+m) (E j) ≤ L)
    {f : AbsoluteValue K ℝ → ℝ} (hf : finiteTerms f)
    (hu : ∀ b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u t a b i) ≤ Real.exp (f v)) :
    let r := prefixRank d (m+1) (fun j i => (z j i : K)) u a₀
    let J := Fintype.card (MinorBlock V B (m+1))
    J * (-placeSum f - jetCharge K (d+m) (E t)) ≤
      (r t.val : ℝ) * L + ((r (t.val+1) - r t.val : ℕ) : ℝ) *
        (H t + jetCharge K (d+m) (E t)) +
      (totalWeight K : ℝ) * Real.log (Nat.factorial (r (t.val+1) + J)) := by
  let Z := fun j i => (z j i : K)
  let S := prefixJets d (m+1) Z u a₀ t.val
  let T := nodeJets d (m+1) (Z t) (u t) a₀
  have he : prefixJets d (m+1) Z u a₀ (t.val+1) = S ∪ T := prefix_jets_step t
  have old : ∀ x ∈ S, x ≠ 0 → logHeight x ≤ L := by
    rintro x ⟨j,hj,hx⟩ hn
    exact (node_jet_height (d := d) (m := m) (hE j) (hz j) (hH j) x hx hn).trans (hL j hj)
  have ht : T.Finite := Set.finite_range _
  have h := minor_prefix_price (d := d) (m := m) (S := S) (T := T)
    (hE t) (hz t) (u t) a₀ hf hu (hP.1 t) (hP.2.1 t)
    (prefix_jets_finite t.val) ht old (node_jet_height (d := d) (m := m) (hE t) (hz t) (hH t))
    (fun b x hx => prefix_jet_zero hP t b (he.symm ▸ hx))
    (node_jet_change (d := d) (m := m+1) (Z t) (u t) a₀)
  rw [← he] at h
  exact h

end FormalDerivative.Szpiro.FieldProfile.Line
