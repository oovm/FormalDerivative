import FormalDerivativeSzpiro.MarkedReductionNorm

/-! A fixed relation between columns can be tested at arbitrarily large
primes. The matrix witnessing factorization is allowed to change at every
prime. We clear denominators on the relation, never on those witnesses. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Matrix
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {I J R : Type*} [Fintype I] [Fintype J]

def factorsOften (A : Matrix I J (𝓞 K)) (B : Matrix R J (𝓞 K)) : Prop :=
  ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (red : 𝓞 K →+* ZMod p)
    (G : Matrix R I (ZMod p)), n < p ∧ G * A.map red = B.map red

theorem integral_relations {A : Matrix I J (𝓞 K)} {B : Matrix R J (𝓞 K)}
    (h : factorsOften A B) {x : J → 𝓞 K} (hx : A *ᵥ x = 0) : B *ᵥ x = 0 := by
  funext r
  change (B *ᵥ x) r = 0
  by_contra hn
  let D := Ideal.span {(B *ᵥ x) r}
  obtain ⟨p,hp,red,G,hbig,he⟩ := h (Ideal.absNorm D)
  have ha : A.map red *ᵥ (red ∘ x) = 0 := by
    funext i
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  have hb : (B *ᵥ x) r ∈ RingHom.ker red := by
    rw [RingHom.mem_ker, RingHom.map_mulVec, ← he, ← mulVec_mulVec, ha, mulVec_zero,
      Pi.zero_apply]
  have hd : Ideal.absNorm (RingHom.ker red) ∣ Ideal.absNorm D :=
    Ideal.absNorm_dvd_absNorm_of_le (((RingHom.ker red).span_singleton_le_iff_mem).mpr hb)
  rw [zmod_kernel_norm] at hd
  exact hbig.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero fun hz =>
    hn (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz))) hd)

theorem field_relations {A : Matrix I J (𝓞 K)} {B : Matrix R J (𝓞 K)}
    (h : factorsOften A B) {x : J → K}
    (hx : A.map (algebraMap (𝓞 K) K) *ᵥ x = 0) :
    B.map (algebraMap (𝓞 K) K) *ᵥ x = 0 := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰ x
  choose y hy using hd
  let f := algebraMap (𝓞 K) K
  have he : f ∘ y = f d • x := by
    funext j
    change f (y j) = f d * x j
    simpa only [Algebra.smul_def] using hy j
  have ha : A *ᵥ y = 0 := by
    funext i
    apply IsFractionRing.injective (𝓞 K) K
    change f ((A *ᵥ y) i) = f 0
    rw [RingHom.map_mulVec, he, mulVec_smul, show A.map f *ᵥ x = 0 from hx,
      smul_zero, Pi.zero_apply, map_zero]
  have hb := integral_relations h ha
  have hd0 : f d ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective (𝓞 K) K)).mpr
    (nonZeroDivisors.ne_zero d.property)
  funext r
  apply mul_left_cancel₀ hd0
  change (f d • (B.map f *ᵥ x)) r = f d * 0
  rw [← mulVec_smul, ← he, ← RingHom.map_mulVec, hb, Pi.zero_apply, map_zero, mul_zero]

/-- The lift is over the field. There is no claim that it is integral
or that it reduces to the particular decoder chosen at any prime. -/
theorem factor_over_field {A : Matrix I J (𝓞 K)} {B : Matrix R J (𝓞 K)}
    (h : factorsOften A B) :
    ∃ G : Matrix R I K, G * A.map (algebraMap (𝓞 K) K) = B.map (algebraMap (𝓞 K) K) := by
  let a := (A.map (algebraMap (𝓞 K) K)).mulVecLin
  let b := (B.map (algebraMap (𝓞 K) K)).mulVecLin
  have hk : LinearMap.ker a ≤ LinearMap.ker b := fun _ hx => field_relations h hx
  let d := ((LinearMap.ker a).liftQ b hk).comp a.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g,hg⟩ := d.exists_extend
  refine ⟨g.toMatrix', Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  let y : LinearMap.range a := ⟨a x, x, rfl⟩
  change (g.comp (LinearMap.range a).subtype) y = b x
  rw [hg]
  exact congrArg ((LinearMap.ker a).liftQ b hk)
    (a.quotKerEquivRange.symm_apply_apply ((LinearMap.ker a).mkQ x))

end FormalDerivative.Szpiro.FieldProfile.Line
