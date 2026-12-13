import FormalDerivativeSzpiro.MarkedPointPacking

/-! Divide each exponent by L. The quotient table fits the smaller
simplex, while all residues fit one L-box, independently of the scale. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Finset
open scoped Classical

variable {D d m L n B M : ℕ}

theorem point_index_ratio (V : Type*) [Fintype V] (hL : 0 < L) (hD : D ≤ L*m) :
    (pointIndices V D).card ≤ (pointIndices V m).card * L ^ Fintype.card V := by
  let U := ↥(pointIndices V D)
  let q (a : U) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => a.val i / L)
  have hq (a : U) : q a ∈ pointIndices V m := by
    rw [point_index_mem]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le L)
    refine lt_of_le_of_lt ?_ (((point_index_mem _).mp a.property).trans_le hD)
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_div_le (a.val i) L
  let split (a : U) : ↥(pointIndices V m) × (V → Fin L) :=
    (⟨q a,hq a⟩,fun i => ⟨a.val i % L,Nat.mod_lt _ hL⟩)
  have hi : Function.Injective split := by
    intro a b h
    apply Subtype.ext
    ext i
    have e : a.val i / L = b.val i / L := congrArg (fun x => x.1.val i) h
    have f : a.val i % L = b.val i % L := congrArg (fun x => (x.2 i).val) h
    exact (Nat.mod_add_div (a.val i) L).symm.trans (by rw [e,f,Nat.mod_add_div])
  simpa only [U,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective split hi

theorem point_dimension_gap (V : Type*) [Fintype V] (hm : 0 < m) (hL : 0 < L)
    (hd : d+m ≤ L*m) (h : M * L ^ Fintype.card V < n * B) :
    M * (pointIndices V (d+m)).card < n * ((pointIndices V m).card * B) := by
  have hp : 0 < (pointIndices V m).card := card_pos.mpr
    ⟨0,(point_index_mem _).mpr (by simpa using hm)⟩
  refine lt_of_le_of_lt (Nat.mul_le_mul_left M (point_index_ratio V hL hd)) ?_
  calc
    _ = (M * L ^ Fintype.card V) * (pointIndices V m).card := by ring
    _ < (n * B) * (pointIndices V m).card := Nat.mul_lt_mul_of_pos_right h hp
    _ = _ := by ring

end FormalDerivative.Szpiro.FieldProfile.Line
