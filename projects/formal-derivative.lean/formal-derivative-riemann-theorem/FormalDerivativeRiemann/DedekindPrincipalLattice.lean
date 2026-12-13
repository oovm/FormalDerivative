import FormalDerivativeRiemann.DedekindOrbitIntegral

/-! A single generator of the ideal quotient controls both the change of
covolume and the bijection of embedded lattice points. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField NumberField.mixedEmbedding FormalDerivativeElementary
open scoped Classical nonZeroDivisors Real ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1100000

variable {K : Type*} [Field K] [NumberField K]
variable {I J : (FractionalIdeal (𝓞 K)⁰ K)ˣ} {q : K}

theorem principal_of_same_class (h : ClassGroup.mk K I = ClassGroup.mk K J) :
    ∃ q : K, q ≠ 0 ∧ J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val := by
  have hp : ClassGroup.mk K (J / I) = 1 := by rw [map_div, h, div_self']
  obtain ⟨q, hq⟩ := (FractionalIdeal.isPrincipal_iff (J / I).val).mp
    (ClassGroup.mk_eq_one_iff.mp hp)
  refine ⟨q, FractionalIdeal.spanSingleton_ne_zero_iff.mp (hq ▸ (J / I).ne_zero), ?_⟩
  rw [← hq, ← Units.val_mul, div_mul_cancel]

theorem traceVolume_principal (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val) :
    traceVolume J = mixedEmbedding.norm (mixedEmbedding K q) * traceVolume I := by
  rw [traceVolume_eq, traceVolume_eq, h, map_mul, FractionalIdeal.absNorm_span_singleton,
    norm_eq_norm, Rat.cast_mul, mul_assoc]

private noncomputable def principalPoint
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val)
    (y : idealLattice K I) : idealLattice K J :=
  ⟨mixedEmbedding K q * y.val, by
    obtain ⟨a, ha, he⟩ := (mem_idealLattice K I).mp y.property
    exact (mem_idealLattice K J).mpr ⟨q * a, (FractionalIdeal.eq_spanSingleton_mul.mp h).2 a ha,
      by rw [map_mul, he]⟩⟩

noncomputable def principalLatticeEquiv (hq : q ≠ 0)
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val) :
    idealLattice K I ≃ idealLattice K J :=
  Equiv.ofBijective (principalPoint h) (by
    constructor
    · intro y z he
      have he' : mixedEmbedding K q * y.val = mixedEmbedding K q * z.val :=
        congrArg Subtype.val he
      have hx := congrArg (fun u => mixedEmbedding K q⁻¹ * u) he'
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq, map_one, one_mul] at hx
      exact Subtype.ext hx
    · intro y
      obtain ⟨a, ha, he⟩ := (mem_idealLattice K J).mp y.property
      obtain ⟨b, hb, rfl⟩ := (FractionalIdeal.eq_spanSingleton_mul.mp h).1 a ha
      refine ⟨⟨mixedEmbedding K b, (mem_idealLattice K I).mpr ⟨b,hb,rfl⟩⟩, Subtype.ext ?_⟩
      exact (map_mul (mixedEmbedding K) q b).symm.trans he)

theorem principalLatticeEquiv_apply (hq : q ≠ 0)
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val) (y : idealLattice K I) :
    (principalLatticeEquiv hq h y).val = mixedEmbedding K q * y.val := rfl

theorem idealSum_principal (hq : q ≠ 0)
    (h : J.val = FractionalIdeal.spanSingleton (𝓞 K)⁰ q * I.val) (f : mixedSpace K → ℂ) :
    (∑' y : idealLattice K I, f (mixedEmbedding K q * y.val)) =
      ∑' z : idealLattice K J, f z.val :=
  (principalLatticeEquiv hq h).tsum_eq (fun z => f z.val)

end FormalDerivativeRiemann.Dedekind
