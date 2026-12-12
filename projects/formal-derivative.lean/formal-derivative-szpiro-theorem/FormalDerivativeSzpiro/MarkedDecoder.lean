import FormalDerivativeSzpiro.MarkedFactor

/-! Take the constant part of a normalized certificate at one target.
All alternatives are columns of one linear system, so the decoder over K
must be simultaneous. Its size remains subject to the product formula. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Matrix Height
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]
variable {I C L : Type*} [Fintype I] [Fintype C] [Fintype L] [DecidableEq C]

def decodesOften (P : L → Matrix I C (𝓞 K)) : Prop :=
  ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p)
    (G : Matrix C I (ZMod p)), n < p ∧ ∀ l, G * (P l).map red = 1

theorem common_decoder {P : L → Matrix I C (𝓞 K)} (h : decodesOften P) :
    ∃ G : Matrix C I K, ∀ l, G * (P l).map (algebraMap (𝓞 K) K) = 1 := by
  let A : Matrix I (L × C) (𝓞 K) := Matrix.of fun i j => P j.1 i j.2
  let B : Matrix C (L × C) (𝓞 K) := Matrix.of fun c j => (1 : Matrix C C (𝓞 K)) c j.2
  have hAB : factorsOften A B := by
    intro n
    obtain ⟨p,hp,red,G,hn,he⟩ := h n
    refine ⟨p,hp,red,G,hn,?_⟩
    ext r ⟨l,c⟩
    change (G * (P l).map red) r c = red ((1 : Matrix C C (𝓞 K)) r c)
    rw [he l, Matrix.one_apply, Matrix.one_apply, apply_ite red, map_one, map_zero]
  obtain ⟨G,he⟩ := factor_over_field hAB
  refine ⟨G, fun l => ?_⟩
  ext r c
  change (G * A.map (algebraMap (𝓞 K) K)) r (l,c) = _
  rw [he]
  change algebraMap (𝓞 K) K ((1 : Matrix C C (𝓞 K)) r c) = _
  rw [Matrix.one_apply, Matrix.one_apply, apply_ite (algebraMap (𝓞 K) K), map_one, map_zero]

theorem decoder_price [Nonempty I]
    {δ B : ℝ} {S : Set K} {z : K} {x y : 𝓞 K} {T : ℕ}
    (hz : badPoint δ B S z) (hxy : boxedPair z x y) (hT : 0 < T)
    {P : L → Matrix I C (𝓞 K)} (h : decodesOften P)
    (c : C) (hp : ∀ v : AbsoluteValue K ℝ, ∃ l, ∀ i,
      v (P l i c : K) ≤ min (v ((x : K)^T)) (v ((y : K)^T))) :
    ∃ G : Matrix C I K, (∀ l, G * (P l).map (algebraMap (𝓞 K) K) = 1) ∧
      ∀ g : AbsoluteValue K ℝ → ℝ, finiteTerms g →
        (∀ v, ∀ i, v (G c i) ≤ Real.exp (g v)) →
        T * (joint z + B) + δ * (T * markedHeight z) <
          placeSum g + (totalWeight K : ℝ) * Real.log (Fintype.card I) := by
  obtain ⟨G,he⟩ := common_decoder h
  refine ⟨G,he,fun g hg hG => ?_⟩
  exact marked_matrix_price hz hxy hT G (fun l => (P l).map (algebraMap (𝓞 K) K))
    c c (w := 1) one_ne_zero (fun l => by rw [he l, Matrix.one_apply_eq]) hg hp hG

end FormalDerivative.Szpiro.FieldProfile.Line
