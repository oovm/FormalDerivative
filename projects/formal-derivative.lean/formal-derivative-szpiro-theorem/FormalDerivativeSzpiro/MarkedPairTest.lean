import FormalDerivativeSzpiro.MarkedResidue

/-! A two-row test of the constant-term criterion on the very same
points as the height obstruction. Even arbitrarily large powers pass. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height Matrix
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

def pairProbe (x y : 𝓞 K) (T : ℕ) (l : Bool) : Matrix (Fin 2) Unit (𝓞 K) :=
  Matrix.of fun i _ => if l then ![x^T,0] i else ![0,y^T] i

omit [NumberField K] in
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

/-- One prime and one reduction work for every marked point in the
finite list, even when the power is chosen after the prime. -/
theorem pair_test_batch {J : Type*} [Fintype J] {x y : J → 𝓞 K} {z : J → K}
    (h : ∀ j, boxedPair (z j) (x j) (y j)) :
    ∃ n : ℕ, ∀ (p : ℕ) [Fact p.Prime], n < p → ∀ red : 𝓞 K →+* ZMod p,
      ∀ j T, ∃ G : Matrix Unit (Fin 2) (ZMod p),
        ∀ l, G * (pairProbe (x j) (y j) T l).map red = 1 := by
  let d := ∏ j, x j * y j
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero
    (by exact_mod_cast (h j).1) (by exact_mod_cast (h j).2.1)
  refine ⟨Ideal.absNorm (Ideal.span {d}), ?_⟩
  intro p hp hn red j T
  have hred : red d ≠ 0 := by
    intro he
    have hmem : d ∈ RingHom.ker red := he
    have hv := Ideal.absNorm_dvd_absNorm_of_le
      (((RingHom.ker red).span_singleton_le_iff_mem).mpr hmem)
    rw [zmod_kernel_norm] at hv
    exact hn.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero fun hz =>
      hd (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz))) hv)
  unfold d at hred
  rw [map_prod, Finset.prod_ne_zero_iff] at hred
  have hj := hred j (Finset.mem_univ _)
  rw [map_mul] at hj
  have hx := left_ne_zero_of_mul hj
  have hy := right_ne_zero_of_mul hj
  refine ⟨Matrix.of fun _ i => ![(red (x j)^T)⁻¹, (red (y j)^T)⁻¹] i, ?_⟩
  intro l
  ext r c
  cases r
  cases c
  cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pairProbe, hx, hy]

end FormalDerivative.Szpiro.FieldProfile.Line
