import FormalDerivativeSzpiro.MarkedMatrixLift

/-! An explicit lift threshold for a normalized matrix entry. Bounds
on the input entries suffice; no estimate on the output is assumed. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]
variable {ι L R C : Type*} [Fintype ι]

omit [NumberField K] in
theorem unit_error_bound (G : Matrix R ι (𝓞 K)) (P : Matrix ι C (𝓞 K))
    (r : R) (c : C) (v : InfinitePlace K) (A B : ℝ)
    (hg : ∀ i, v (G r i : K) ≤ Real.exp A)
    (hp : ∀ i, v (P i c : K) ≤ Real.exp B) :
    v (((G * P) r c - 1 : 𝓞 K) : K) ≤
      1 + (Fintype.card ι : ℝ) * Real.exp (A + B) := by
  let f : ι → K := fun i => (G r i : K) * (P i c : K)
  have he : (((G * P) r c - 1 : 𝓞 K) : K) = (∑ i, f i) + -(1 : K) := by
    rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one, RingHom.map_matrix_mul,
      Matrix.mul_apply, sub_eq_add_neg]
    rfl
  have hb : v (∑ i, f i) ≤ (Fintype.card ι : ℝ) * Real.exp (A + B) := by
    refine le_trans (v.val.sum_le _ _) ?_
    have h (i : ι) : v.val (f i) ≤ Real.exp (A+B) := by
      unfold f
      rw [map_mul, Real.exp_add]
      exact mul_le_mul (hg i) (hp i) (v.val.nonneg _) (Real.exp_pos _).le
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [he, add_comm (1 : ℝ)]
  refine (v.val.add_le _ _).trans (add_le_add hb ?_)
  simp

noncomputable def unitErrorLog (m : ℕ) (A B : ℝ) : ℝ :=
  Real.log (1 + (m : ℝ) * Real.exp (A+B))

theorem normalized_matrix_price [Nonempty ι]
    {δ B : ℝ} {S : Set K} {z : K} {x y : 𝓞 K} {T : ℕ}
    (hz : badPoint δ B S z) (hxy : boxedPair z x y) (hT : 0 < T)
    (I : Ideal (𝓞 K)) (G : Matrix R ι (𝓞 K)) (P : L → Matrix ι C (𝓞 K))
    (r : R) (c : C)
    (he : ∀ l, (G.map (Ideal.Quotient.mk I) * (P l).map (Ideal.Quotient.mk I)) r c = 1)
    {g : AbsoluteValue K ℝ → ℝ} (hg : finiteTerms g)
    (hp : ∀ v : AbsoluteValue K ℝ, ∃ l, ∀ i,
      v (P l i c : K) ≤ min (v ((x : K)^T)) (v ((y : K)^T)))
    (hG : ∀ v : AbsoluteValue K ℝ, ∀ i, v (G r i : K) ≤ Real.exp (g v))
    (U : L → InfinitePlace K → ℝ)
    (hP : ∀ l, ∀ v : InfinitePlace K, ∀ i, v (P l i c : K) ≤ Real.exp (U l v))
    (hI : ∀ l, Real.exp (∑ v : InfinitePlace K, (v.mult : ℝ) *
      unitErrorLog (Fintype.card ι) (g v.val) (U l v)) < Ideal.absNorm I) :
    T * (joint z + B) + δ * (T * markedHeight z) <
      placeSum g + (totalWeight K : ℝ) * Real.log (Fintype.card ι) := by
  refine congruent_matrix_price hz hxy hT I G P r c (u := 1) one_ne_zero
    (fun l => (he l).trans (map_one _).symm)
    (fun l v => unitErrorLog (Fintype.card ι) (g v.val) (U l v)) ?_ hI hg hp hG
  intro l v
  rw [unitErrorLog, Real.exp_log (by positivity)]
  exact unit_error_bound G (P l) r c v _ _ (hG v.val) (hP l v)

end FormalDerivative.Szpiro.FieldProfile.Line
