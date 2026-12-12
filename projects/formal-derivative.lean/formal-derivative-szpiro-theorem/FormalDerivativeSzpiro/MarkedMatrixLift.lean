import FormalDerivativeSzpiro.MarkedCongruence

/-! Lift a specified entry of a product of reduced matrices. The
modulus must pay for the actual difference, not just its residue. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]
variable {ι L R C : Type*} [Fintype ι]

theorem lift_matrix_entry (I : Ideal (𝓞 K)) (G : Matrix R ι (𝓞 K))
    (P : Matrix ι C (𝓞 K)) (r : R) (c : C) (u : 𝓞 K)
    (he : (G.map (Ideal.Quotient.mk I) * P.map (Ideal.Quotient.mk I)) r c =
      Ideal.Quotient.mk I u)
    (D : InfinitePlace K → ℝ)
    (hd : ∀ v : InfinitePlace K, v (((G * P) r c - u : 𝓞 K) : K) ≤ Real.exp (D v))
    (hI : Real.exp (∑ v : InfinitePlace K, (v.mult : ℝ) * D v) < Ideal.absNorm I) :
    (G.map (algebraMap (𝓞 K) K) * P.map (algebraMap (𝓞 K) K)) r c = (u : K) := by
  rw [← RingHom.map_matrix_mul] at he ⊢
  rw [lift_congruent he D hd hI]

/-- The common residue may be normalized to 1. Only the chosen output
entry needs a size bound, and its bound may depend on the alternative. -/
theorem congruent_matrix_price [Nonempty ι]
    {δ B : ℝ} {S : Set K} {z : K} {x y : 𝓞 K} {T : ℕ}
    (hz : badPoint δ B S z) (hxy : boxedPair z x y) (hT : 0 < T)
    (I : Ideal (𝓞 K)) (G : Matrix R ι (𝓞 K)) (P : L → Matrix ι C (𝓞 K))
    (r : R) (c : C) {u : 𝓞 K} (hu : u ≠ 0)
    (he : ∀ l, (G.map (Ideal.Quotient.mk I) * (P l).map (Ideal.Quotient.mk I)) r c =
      Ideal.Quotient.mk I u)
    (D : L → InfinitePlace K → ℝ)
    (hd : ∀ l, ∀ v : InfinitePlace K,
      v (((G * P l) r c - u : 𝓞 K) : K) ≤ Real.exp (D l v))
    (hI : ∀ l, Real.exp (∑ v : InfinitePlace K, (v.mult : ℝ) * D l v) < Ideal.absNorm I)
    {g : AbsoluteValue K ℝ → ℝ} (hg : finiteTerms g)
    (hp : ∀ v : AbsoluteValue K ℝ, ∃ l, ∀ i,
      v (P l i c : K) ≤ min (v ((x : K)^T)) (v ((y : K)^T)))
    (hG : ∀ v : AbsoluteValue K ℝ, ∀ i, v (G r i : K) ≤ Real.exp (g v)) :
    T * (joint z + B) + δ * (T * markedHeight z) <
      placeSum g + (totalWeight K : ℝ) * Real.log (Fintype.card ι) := by
  have hw : (u : K) ≠ 0 := by exact_mod_cast hu
  exact marked_matrix_price hz hxy hT (G.map (algebraMap (𝓞 K) K))
    (fun l => (P l).map (algebraMap (𝓞 K) K)) r c hw
    (fun l => lift_matrix_entry I G (P l) r c u (he l) (D l) (hd l) (hI l)) hg hp hG

end FormalDerivative.Szpiro.FieldProfile.Line
