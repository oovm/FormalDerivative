import FormalDerivativeSzpiro.MarkedJetRow

/-! Simultaneous Hasse conditions with fixed nodes, orders, weights and
degree cap. Neither the polynomial coefficients nor the prime must be fixed. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField
open scoped Classical

variable {A R I J : Type*} [CommRing A] [CommRing R] [Fintype I]

/-- Each test selects one point, one order, and one linear combination.
Different tests can refer to the same point or to the same order. -/
def jetSolves (f : A →+* R) (d : ℕ) (z : J → A) (k : J → ℕ) (w : J → I → A) (b : J → A) :=
  ∃ P : I → R[X], (∀ i, (P i).natDegree ≤ d) ∧
    ∀ j, ∑ i, f (w j i) * eval (f (z j)) (hasseDeriv (k j) (P i)) = f (b j)

noncomputable def jetTable (d : ℕ) (z : J → A) (k : J → ℕ) (w : J → I → A) :
    Matrix (I × Fin (d+1)) J A :=
  Matrix.of fun t j => w j t.1 * eval (z j) (hasseDeriv (k j) ((X : A[X]) ^ t.2.val))

theorem jet_table_read (f : A →+* R) (d : ℕ) (z : J → A) (k : J → ℕ) (w : J → I → A)
    (G : Matrix Unit (I × Fin (d+1)) R) (j : J) :
    (G * (jetTable d z k w).map f) () j =
      ∑ i, f (w j i) * eval (f (z j))
        (hasseDeriv (k j) (jetPoly (fun n => G () (i,n)))) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jet_poly_read, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Matrix.map_apply, jetTable, Matrix.of_apply, map_mul,
    ← eval_map_apply, ← hasseDeriv_map, Polynomial.map_pow, map_X]
  ring

variable {K : Type*} [Field K] [NumberField K] [Fintype J]

theorem jet_lift {d : ℕ} {z : J → 𝓞 K} {k : J → ℕ} {w : J → I → 𝓞 K} {b : J → 𝓞 K}
    (h : ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p),
      n < p ∧ jetSolves red d z k w b) :
    jetSolves (algebraMap (𝓞 K) K) d z k w b := by
  let B : Matrix Unit J (𝓞 K) := Matrix.of fun _ j => b j
  have ho : factorsOften (jetTable d z k w) B := by
    intro n
    obtain ⟨p,hp,red,hbig,P,hdeg,he⟩ := h n
    let G : Matrix Unit (I × Fin (d+1)) (ZMod p) :=
      Matrix.of fun _ t => (P t.1).coeff t.2.val
    refine ⟨p,hp,red,G,hbig,?_⟩
    ext r j
    cases r
    rw [jet_table_read]
    have hc (i : I) : jetPoly (fun t : Fin (d+1) => G () (i,t)) = P i :=
      jet_poly_coeff (hdeg i)
    simp_rw [hc]
    exact he j
  obtain ⟨G,hG⟩ := factor_over_field ho
  refine ⟨fun i => jetPoly (fun t : Fin (d+1) => G () (i,t)), fun i => jet_poly_degree _, ?_⟩
  intro j
  exact (jet_table_read (algebraMap (𝓞 K) K) d z k w G j).symm.trans
    (congrArg (fun M : Matrix Unit J K => M () j) hG)

end FormalDerivative.Szpiro.FieldProfile.Line
