import FormalDerivativeSchanuel.FieldTrdeg
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Separating logarithm directions by higher derivatives

The Lucas step is arithmetic. The independence of the derivative
family is a separate input to the field-theoretic statements.
-/

namespace FormalDerivativeSchanuel.Positive.JetDirections

/-- The low digits of j are unchanged by a multiple of p^a. -/
theorem stride_choose {p : ℕ} [Fact p.Prime] (a m j : ℕ) (hj : j < p ^ a) :
    (j + p ^ a * m).choose j ≡ 1 [MOD p] := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction a generalizing j with
  | zero =>
    have hz : j = 0 := by simpa using hj
    simp [hz, Nat.ModEq.refl]
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p := p) (n := j + p * (p ^ a * m)) (k := j)
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hp, Nat.choose_self, one_mul] at h
    apply h.trans
    apply ih
    rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]
    exact hj

variable {K F C ι : Type*} [Field K] [Field F] [Field C] [Algebra K C] [Algebra F C]

/-- The coordinates of all orders, including order zero. -/
def jets (D : ℕ → C → C) (u : ι → C) (ij : ι × ℕ) : C :=
  D ij.2 (u ij.1)

/-- A new logarithm outside the old linear span cannot be algebraic
over the old derivatives. The independence input includes the new
direction and is over the chosen coefficient field F. -/
theorem mem_span_of_algebraic
    (S : Submodule K C) (D : ℕ → C → C) (hzero : ∀ x, D 0 x = x)
    (hd : ∀ v : Option ι → C, (∀ i, v i ∈ S) → LinearIndependent K v →
      AlgebraicIndependent F (jets D v))
    {u : ι → C} (hu : ∀ i, u i ∈ S) (hli : LinearIndependent K u)
    {z : C} (hz : z ∈ S)
    (ha : IsAlgebraic (Algebra.adjoin F (Set.range (jets D u))) z) :
    z ∈ Submodule.span K (Set.range u) := by
  by_contra hn
  let v : Option ι → C := fun o => o.elim z u
  have hli' : LinearIndependent K v := linearIndependent_option.mpr ⟨hli, hn⟩
  have hi := hd v (by intro i; cases i with
                      | none => exact hz
                      | some j => exact hu j) hli'
  let f : Option (ι × ℕ) → Option ι × ℕ :=
    fun o => o.elim (none, 0) (fun p => (some p.1, p.2))
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp [f, Prod.ext_iff] at h ⊢
    exact h
  have he : jets D v ∘ f = fun o => o.elim z (jets D u) := by
    funext i
    cases i with
    | none => exact hzero z
    | some p => rfl
  have hfull := hi.comp f hf
  rw [he] at hfull
  exact (AlgebraicIndependent.option_iff.mp hfull).2 ha

end FormalDerivativeSchanuel.Positive.JetDirections
