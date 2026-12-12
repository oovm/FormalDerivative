import FormalDerivativeSzpiro.MarkedDecoder

/-! The constant term alone tests existence, not the height of a
decoder. A single denominator controls all alternatives and reductions. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Matrix
open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]
variable {I C L : Type*} [Fintype I] [Fintype C] [DecidableEq C]

theorem integral_decoder {P : L → Matrix I C (𝓞 K)} {G : Matrix C I K}
    (h : ∀ l, G * (P l).map (algebraMap (𝓞 K) K) = 1) :
    ∃ (d : 𝓞 K) (U : Matrix C I (𝓞 K)), d ≠ 0 ∧ ∀ l, U * P l = d • (1 : Matrix C C (𝓞 K)) := by
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰
    (fun j : C × I => G j.1 j.2)
  choose y hy using hd
  let U : Matrix C I (𝓞 K) := Matrix.of fun c i => y (c,i)
  let f := algebraMap (𝓞 K) K
  have hu : U.map f = f d • G := by
    ext c i
    change f (y (c,i)) = f d * G c i
    simpa only [Algebra.smul_def] using hy (c,i)
  refine ⟨d,U,nonZeroDivisors.ne_zero d.property,fun l => ?_⟩
  ext r c
  change f ((U * P l) r c) = f ((d : 𝓞 K) * (1 : Matrix C C (𝓞 K)) r c)
  rw [RingHom.map_matrix_mul, hu, Matrix.smul_mul, show G * (P l).map f = 1 from h l,
    Matrix.smul_apply, smul_eq_mul, map_mul, Matrix.one_apply, Matrix.one_apply,
    apply_ite f, map_one, map_zero]

omit [Fintype C] in
theorem reduce_decoder {P : L → Matrix I C (𝓞 K)}
    {d : 𝓞 K} {U : Matrix C I (𝓞 K)} (hd : d ≠ 0)
    (hu : ∀ l, U * P l = d • (1 : Matrix C C (𝓞 K)))
    {p : ℕ} [Fact p.Prime] (red : 𝓞 K →+* ZMod p)
    (hp : Ideal.absNorm (Ideal.span {d}) < p) :
    ∃ G : Matrix C I (ZMod p), ∀ l, G * (P l).map red = 1 := by
  have hn : red d ≠ 0 := by
    intro he
    have hmem : d ∈ RingHom.ker red := he
    have hv := Ideal.absNorm_dvd_absNorm_of_le
      (((RingHom.ker red).span_singleton_le_iff_mem).mpr hmem)
    rw [zmod_kernel_norm] at hv
    exact hp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero fun hz =>
      hd (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hz))) hv)
  refine ⟨(red d)⁻¹ • U.map red, fun l => ?_⟩
  rw [Matrix.smul_mul]
  ext r c
  rw [Matrix.smul_apply, smul_eq_mul, ← RingHom.map_matrix_mul, hu l, Matrix.smul_apply,
    smul_eq_mul, map_mul, inv_mul_cancel_left₀ hn, Matrix.one_apply, Matrix.one_apply,
    apply_ite red, map_one, map_zero]

/-- The supply of residue maps is separate from the linear problem. -/
theorem decodes_iff [Fintype L] (P : L → Matrix I C (𝓞 K))
    (supply : ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime) (_ : 𝓞 K →+* ZMod p), n < p) :
    decodesOften P ↔ ∃ G : Matrix C I K, ∀ l, G * (P l).map (algebraMap (𝓞 K) K) = 1 := by
  refine ⟨common_decoder, ?_⟩
  rintro ⟨G,hG⟩ n
  obtain ⟨d,U,hd,hu⟩ := integral_decoder hG
  obtain ⟨p,hp,red,hn⟩ := supply (max n (Ideal.absNorm (Ideal.span {d})))
  obtain ⟨H,hH⟩ := reduce_decoder hd hu red (max_lt_iff.mp hn).2
  exact ⟨p,hp,red,H,(max_lt_iff.mp hn).1,hH⟩

end FormalDerivative.Szpiro.FieldProfile.Line
