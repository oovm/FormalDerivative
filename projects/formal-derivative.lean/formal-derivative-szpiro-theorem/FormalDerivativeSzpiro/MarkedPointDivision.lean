import FormalDerivativeSzpiro.MarkedPointFrobenius

/-! The total of all residual exponents is at most r(q-1).
The strict endpoint recovers exactly mq in one variable. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {q m : ℕ}

theorem point_index_division (hq : 0 < q) (a : V →₀ ℕ)
    (ha : q * m + Fintype.card V * (q-1) < a.degree) :
    ∃ b c : V →₀ ℕ, a = q • b + c ∧ m < b.degree ∧ c.degree ≤ Fintype.card V * (q-1) := by
  let b : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => a i / q)
  let c : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => a i % q)
  have he : a = q • b + c := by
    ext i
    change a i = q * (a i / q) + a i % q
    rw [add_comm,Nat.mod_add_div]
  have hc : c.degree ≤ Fintype.card V * (q-1) := by
    rw [Finsupp.degree_eq_sum]
    calc
      _ ≤ ∑ _i : V, (q-1) := sum_le_sum fun i _ =>
        Nat.le_sub_one_of_lt (Nat.mod_lt (a i) hq)
      _ = _ := by simp
  refine ⟨b,c,he,?_,hc⟩
  rw [he,map_add,map_nsmul,smul_eq_mul] at ha
  by_contra! hb
  exact ha.not_ge (Nat.add_le_add (Nat.mul_le_mul_left q hb) hc)

end FormalDerivative.Szpiro.FieldProfile.Line
