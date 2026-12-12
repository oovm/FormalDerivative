import FormalDerivativeSzpiro.MarkedResidue

/-! A two-row test of the constant-term criterion on the very same
points as the height obstruction. Even arbitrarily large powers pass. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Matrix
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

def pairProbe (x y : 𝓞 K) (T : ℕ) (l : Bool) : Matrix (Fin 2) Unit (𝓞 K) :=
  Matrix.of fun i _ => if l then ![x^T,0] i else ![0,y^T] i

theorem pair_test {x y : 𝓞 K} (hx : (x : K) ≠ 0) (hy : (y : K) ≠ 0) (T : ℕ) :
    ∃ G : Matrix Unit (Fin 2) K,
      ∀ l, G * (pairProbe x y T l).map (algebraMap (𝓞 K) K) = 1 := by
  refine ⟨Matrix.of fun _ i => ![((x : K)^T)⁻¹, ((y : K)^T)⁻¹] i, ?_⟩
  intro l
  ext r c
  cases r
  cases c
  cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pairProbe,
    ← RingOfIntegers.coe_eq_algebraMap, hx, hy]

theorem pair_test_price {δ B : ℝ} {S : Set K} {z : K} {x y : 𝓞 K} {T : ℕ}
    (hz : badPoint δ B S z) (hxy : boxedPair z x y) (hT : 0 < T)
    (supply : ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : 𝓞 K →+* ZMod p), n < p) :
    decodesOften (pairProbe x y T) ∧
    ∀ G : Matrix Unit (Fin 2) K,
      (∀ l, G * (pairProbe x y T l).map (algebraMap (𝓞 K) K) = 1) →
      logHeight (G ()) = T * logHeight₁ (rotate (-z)) ∧
      T * (joint z + B) + δ * (T * markedHeight z) < logHeight (G ()) := by
  refine ⟨(decodes_iff _ supply).mpr (pair_test hxy.1 hxy.2.1 T), ?_⟩
  intro G h
  have ha : G () 0 * (x : K)^T = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pairProbe, ← RingOfIntegers.coe_eq_algebraMap]
      using congrArg (fun M : Matrix Unit Unit K => M () ()) (h true)
  have hb : G () 1 * (y : K)^T = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pairProbe, ← RingOfIntegers.coe_eq_algebraMap]
      using congrArg (fun M : Matrix Unit Unit K => M () ()) (h false)
  have he := ha.trans hb.symm
  have hn := ha.trans_ne one_ne_zero
  have row : G () = ![G () 0,G () 1] := by funext i; fin_cases i <;> rfl
  rw [row]
  exact ⟨(pair_output_height hxy.1 he hn).trans (by rw [hxy.2.2.1]),
    marked_pair_price hz hxy hT he hn⟩

end FormalDerivative.Szpiro.FieldProfile.Line
