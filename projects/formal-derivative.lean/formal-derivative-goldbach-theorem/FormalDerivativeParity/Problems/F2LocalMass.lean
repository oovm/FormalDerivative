import FormalDerivativeParity.Problems.F2AdjacentCount

/-! The two unavoidable rational values bound the total loss at the other places. -/

namespace FormalDerivativeParity.F2Leading

open Polynomial Finset
open scoped Classical
noncomputable section

local notation "K" => ZMod 2
local notation "R" => (ZMod 2)[X]

private theorem eval_one {P : R} (hi : Irreducible P) (hd : 2 ≤ P.natDegree)
    (x : K) : P.eval x = 1 := by
  have hz : P.eval x ≠ 0 := hi.not_isRoot_of_natDegree_ne_one (by omega)
  exact (show ∀ a : K, a ≠ 0 → a = 1 by decide) _ hz

/-- Four translates are disjoint: both rational values of a high prime are one. -/
theorem four_copies (S : Finset R) (d : ℕ)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree = d) (hd : 2 ≤ d) :
    S.card * 4 ≤ 2 ^ d := by
  let t (x : K × K) : R := C x.1 + C x.2 * X
  have td (x : K × K) : (t x).natDegree < d := by
    have h₁ := natDegree_add_le (C x.1) (C x.2 * X)
    have h₂ := natDegree_mul_le (p := C x.2) (q := (X : R))
    simp only [natDegree_C, natDegree_X] at h₁ h₂
    unfold t
    omega
  let shift : ↥S × (K × K) → {P : R // P.Monic ∧ P.natDegree = d} :=
    fun x => ⟨x.1.val + t x.2, by
      obtain ⟨mon, _, deg⟩ := hs _ x.1.property
      have lt : (t x.2).natDegree < x.1.val.natDegree := (td x.2).trans_eq deg.symm
      exact ⟨mon.add_of_left (by
          rw [degree_eq_natDegree mon.ne_zero]
          exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr lt)),
        (natDegree_add_eq_left_of_natDegree_lt lt).trans deg⟩⟩
  have inj : Function.Injective shift := by
    rintro ⟨⟨P, hp⟩, a, b⟩ ⟨⟨Q, hq⟩, c, e⟩ eq
    have h : P + t (a,b) = Q + t (c,e) := congrArg Subtype.val eq
    obtain ⟨_, ip, dp⟩ := hs P hp
    obtain ⟨_, iq, dq⟩ := hs Q hq
    have hv (x : K) := congrArg (eval x) h
    simp only [t, eval_add, eval_C, eval_mul, eval_X, eval_one ip (by omega),
      eval_one iq (by omega), add_right_inj] at hv
    have ac : a = c := by simpa using hv 0
    subst c
    have be : b = e := by simpa using hv 1
    subst e
    have pq := add_right_cancel h
    subst Q
    rfl
  have card := Fintype.card_le_of_injective shift inj
  simpa [card_monicDegree, Fintype.card_prod, ZMod.card] using card

/-- The worst possible deficit of a non-linear local factor. -/
def deficit (d : ℕ) : ℝ := 1 / ((2 : ℝ) ^ d - 1) ^ 2

private theorem layer_deficit (S : Finset R) (d : ℕ)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree = d) (hd : 2 ≤ d) :
    (S.card : ℝ) * deficit d ≤ (4 / 9 : ℝ) / 2 ^ d := by
  have hc : (S.card : ℝ) * 4 ≤ 2 ^ d := by exact_mod_cast four_copies S d hs hd
  have h : (4 : ℝ) ≤ 2 ^ d := by
    exact (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd)
  have hp : 0 < (2 : ℝ) ^ d - 1 := by linarith
  calc
    _ ≤ ((2 : ℝ) ^ d / 4) * deficit d := by
      apply mul_le_mul_of_nonneg_right (by linarith)
      unfold deficit
      positivity
    _ ≤ _ := by
      unfold deficit
      field_simp
      nlinarith only [mul_nonneg (by linarith : 0 ≤ (2 : ℝ) ^ d - 4)
        (by linarith : 0 ≤ 7 * (2 : ℝ) ^ d - 4)]

/-- No restriction on the upper degree or on the subset of non-linear primes. -/
theorem total_deficit (S : Finset R)
    (hs : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree) :
    ∑ P ∈ S, deficit P.natDegree ≤ 2 / 9 := by
  suffices bound : ∀ n : ℕ, ∀ T : Finset R, T ⊆ S → (∀ P ∈ T, P.natDegree ≤ n + 1) →
      ∑ P ∈ T, deficit P.natDegree ≤ (2 / 9 : ℝ) * (1 - 1 / 2 ^ n) by
    apply (bound (S.sup natDegree) S (Subset.refl _) (fun P hp =>
      (le_sup (f := natDegree) hp).trans (Nat.le_succ _))).trans
    nlinarith only [show (0 : ℝ) ≤ 1 / 2 ^ (S.sup natDegree) by positivity]
  intro n
  induction n with
  | zero =>
    intro T ht hd
    have empty : T = ∅ := eq_empty_of_forall_notMem fun P hp => by
      have := (hs P (ht hp)).2.2
      have := hd P hp
      omega
    simp [empty]
  | succ n ih =>
    intro T ht hd
    let U := T.filter fun P => P.natDegree = n + 2
    let V := T.filter fun P => P.natDegree ≠ n + 2
    have uprop : ∀ P ∈ U, P.Monic ∧ Irreducible P ∧ P.natDegree = n + 2 := by
      intro P hp
      obtain ⟨h, d⟩ := mem_filter.mp hp
      exact ⟨(hs P (ht h)).1, (hs P (ht h)).2.1, d⟩
    have top : ∑ P ∈ U, deficit P.natDegree ≤ (4 / 9 : ℝ) / 2 ^ (n + 2) := by
      rw [sum_congr rfl (g := fun _ => deficit (n + 2)) (fun P hp => by
        rw [(uprop P hp).2.2]), sum_const, nsmul_eq_mul]
      exact layer_deficit U _ uprop (by omega)
    have base := ih V ((filter_subset _ T).trans ht) (by
      intro P hp
      obtain ⟨h, d⟩ := mem_filter.mp hp
      have := hd P h
      omega)
    rw [← sum_filter_add_sum_filter_not T (fun P => P.natDegree = n + 2)]
    apply (add_le_add top base).trans
    rw [pow_add, pow_succ]
    field_simp
    exact le_of_eq (by ring)

end

end FormalDerivativeParity.F2Leading
