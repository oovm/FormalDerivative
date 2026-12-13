import FormalDerivativeSzpiro.MarkedPrefixRank

/-! A necessary inequality for a simultaneous prefix solution. Neither
the ranks of individual prefixes nor the heights of the solution occur. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Module Submodule MvPolynomial
open scoped Classical WithZero

variable {K V I A B : Type*} [Field K] [NumberField K] [Finite V] [Fintype I]
variable [Nonempty I] [Fintype A] [Fintype B] [DecidableEq B] {n d m : ℕ}

noncomputable def minorOverhead (K : Type*) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  totalWeight K * (N * Real.log N)

theorem minor_log_factorial {a N : ℕ} (h : a ≤ N) :
    Real.log (Nat.factorial a) ≤ (N : ℝ) * Real.log N := by
  have hle := (Nat.factorial_le h).trans (Nat.factorial_le_pow N)
  have hr : (Nat.factorial a : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast hle
  have hp : (0 : ℝ) < Nat.factorial a := by exact_mod_cast Nat.factorial_pos _
  simpa only [Real.log_pow] using Real.log_le_log hp hr

theorem prefix_necessary (hn : 0 < n) {z : Fin n → V → 𝓞 K} {u : Fin n → A → B → I → K} {a₀ : A}
    {P : Fin n → B → I → MvPolynomial V K}
    (hP : pointPrefix d (m+1) (fun j i => (z j i : K)) u a₀ P)
    {E H : Fin n → ℝ} (hE : ∀ j, 0 ≤ E j)
    (hz : ∀ j (v : InfinitePlace K) i, v (z j i : K) ≤ Real.exp (E j))
    (hH : ∀ j a b, logHeight (u j a b - u j a₀ b) ≤ H j)
    {L : Fin n → ℝ} (hL : ∀ t j, j < t → H j + jetCharge K (d+m) (E j) ≤ L t)
    (hl : ∀ t, 0 ≤ L t) (hc : ∀ t, 0 ≤ H t + jetCharge K (d+m) (E t))
    {f : Fin n → AbsoluteValue K ℝ → ℝ} (hf : ∀ t, finiteTerms (f t))
    (hu : ∀ t b (v : AbsoluteValue K ℝ), ∃ a, ∀ i, v (u t a b i) ≤ Real.exp (f t v)) :
    let D := Fintype.card (MinorSlots V I (d+m+1))
    let J := Fintype.card (MinorBlock V B (m+1))
    ∃ t, J * (-placeSum (f t) - jetCharge K (d+m) (E t)) ≤
      D * L t + (D : ℝ) / n * (H t + jetCharge K (d+m) (E t)) +
      minorOverhead K (D+J) := by
  let Z := fun j i => (z j i : K)
  let r := prefixRank d (m+1) Z u a₀
  let D := Fintype.card (MinorSlots V I (d+m+1))
  let J := Fintype.card (MinorBlock V B (m+1))
  have hr (k : ℕ) : r k ≤ D := prefix_rank_bound (d := d) (m := m+1) Z u a₀ k
  obtain ⟨t,ht⟩ := prefix_small_jump hn r (hr n)
  have hinc : ((r (t.val+1) - r t.val : ℕ) : ℝ) ≤ (D : ℝ) / n := by
    rw [le_div_iff₀' (by exact_mod_cast hn : (0:ℝ) < n)]
    exact_mod_cast ht
  refine ⟨t,(prefix_price hP hE hz hH t (hL t) (hf t) (hu t)).trans ?_⟩
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr t.val)) (hl t))
    (mul_le_mul_of_nonneg_right hinc (hc t)))
    (mul_le_mul_of_nonneg_left (minor_log_factorial (Nat.add_le_add_right (hr (t.val+1)) J))
      (Nat.cast_nonneg _))

end FormalDerivative.Szpiro.FieldProfile.Line
