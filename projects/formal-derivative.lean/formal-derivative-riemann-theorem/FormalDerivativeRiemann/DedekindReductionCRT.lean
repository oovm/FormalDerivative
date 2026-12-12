import FormalDerivativeRiemann.DedekindReductionMaps

/-!
# 互素模数上的整数环映射与一次分解偏差
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable (K : Type*) [Field K]

noncomputable def reductionCount (m : ℕ) : ℕ := Nat.card (𝓞 K →+* ZMod m)

noncomputable def reductionCRT {m n : ℕ} (h : m.Coprime n) :
    (𝓞 K →+* ZMod (m*n)) ≃ (𝓞 K →+* ZMod m) × (𝓞 K →+* ZMod n) where
  toFun f :=
    ((RingHom.fst _ _).comp ((ZMod.chineseRemainder h).toRingHom.comp f),
     (RingHom.snd _ _).comp ((ZMod.chineseRemainder h).toRingHom.comp f))
  invFun g := (ZMod.chineseRemainder h).symm.toRingHom.comp (g.1.prod g.2)
  left_inv f := by
    ext x
    exact (ZMod.chineseRemainder h).symm_apply_apply (f x)
  right_inv g := by
    apply Prod.ext
    · ext x
      exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (g.1 x, g.2 x))
    · ext x
      exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (g.1 x, g.2 x))

theorem reductionCount_coprime {m n : ℕ} (h : m.Coprime n) :
    reductionCount K (m*n) = reductionCount K m * reductionCount K n :=
  (Nat.card_congr (reductionCRT K h)).trans (Nat.card_prod _ _)

variable [NumberField K]

theorem reductionCount_two_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    reductionCount K (p*q) = linearMultiplicity K p * linearMultiplicity K q := by
  rw [reductionCount_coprime K ((Nat.coprime_primes hp hq).mpr hne),
    linearMultiplicity_eq_reductions K hp, linearMultiplicity_eq_reductions K hq]
  rfl

theorem splitBias_reductionCount (n : ℕ) :
    splitBias K n = ∑ p ∈ Nat.primesLE n, ((reductionCount K p : ℂ) - 1) * Complex.log p := by
  refine sum_congr rfl fun p hp => ?_
  rw [linearMultiplicity_eq_reductions K (Nat.mem_primesLE.mp hp).2]
  rfl

theorem reductionError_exceeds {ρ : ℂ} (hz : continuedZeta K ρ = 0) (hlt : ρ.re < 1)
    {a : ℝ} (ha : 1/2 < a) (hρ : a < ρ.re) (C : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ C * (n : ℝ)^a <
      ‖(∑ p ∈ Nat.primesLE n, (reductionCount K p : ℂ) * Complex.log p) - n‖ := by
  obtain ⟨n,hn,h⟩ := degreeOneError_exceeds K hz hlt ha hρ C N
  rw [degreeOneError_rational_sum] at h
  have he : ∀ p ∈ Nat.primesLE n, linearMultiplicity K p = reductionCount K p :=
    fun _ hp => linearMultiplicity_eq_reductions K (Nat.mem_primesLE.mp hp).2
  refine ⟨n,hn,?_⟩
  rwa [sum_congr rfl (show ∀ p ∈ Nat.primesLE n, (reductionCount K p : ℂ) * Complex.log p =
    (linearMultiplicity K p : ℂ) * Complex.log p from fun p hp => by rw [he p hp])]

end FormalDerivativeRiemann.Dedekind
