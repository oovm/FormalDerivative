import FormalDerivativeSchanuel.FieldTrdeg

/-!
# Finite differences and degrees of projections

The exponential is used only through additivity and the action of
one scalar. The degree comparisons do not require separability.
-/

namespace FormalDerivativeSchanuel.Positive.ProjectionDegrees

section Edges

variable {C : Type*} [Field C]

/-- Both pairs of directed edges give the same affine displacement. -/
theorem edge_difference (a b c t : C) :
    (b + t * c) - t * (c + t * b) = (b + t * a) - t * (a + t * b) := by
  simp only [mul_add]
  abel

/-- Apply the exponential after Frobenius to the *same* displacement. -/
theorem frobenius_edge_difference (p e : ℕ) [Fact p.Prime] [CharP C p]
    (E : C →+ C) (t : C) (P : C → C)
    (act : ∀ x : C, E (t ^ (p ^ e) * x) = P (E x)) (a b c : C) :
    E ((b + t * c) ^ (p ^ e)) - P (E ((c + t * b) ^ (p ^ e))) =
      E ((b + t * a) ^ (p ^ e)) - P (E ((a + t * b) ^ (p ^ e))) := by
  have h := congrArg (fun x : C => E (x ^ (p ^ e))) (edge_difference a b c t)
  simpa only [sub_pow_char_pow, mul_pow, map_sub, act] using h

end Edges

section Towers

open Module

/-- Compare the two routes from a projected base K to the graph field L.
When the projection degree is unchanged, the degree downstairs is exactly
the degree of the induced map on the graph. -/
theorem projection_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    (U V : IntermediateField K L) [FiniteDimensional U L]
    (h : finrank U L = finrank K V) :
    finrank K U = finrank V L := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < finrank U L from finrank_pos)
  rw [finrank_mul_finrank, mul_comm, h, finrank_mul_finrank]

end Towers

end FormalDerivativeSchanuel.Positive.ProjectionDegrees
