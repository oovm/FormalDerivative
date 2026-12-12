import FormalDerivativeSzpiro.MarkedUnitLift
import Mathlib.RingTheory.WittVector.Compare

/-! A full truncated Witt value and its base value impose different
congruences. No choice of a prime above p is assumed in the norm calculation. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

variable [NumberField K]

theorem reduction_norm {A : Type*} [CommRing A] (f : 𝓞 K →+* A)
    (hf : Function.Surjective f) :
    Ideal.absNorm (RingHom.ker f) = Nat.card A := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv

theorem zmod_kernel_norm {n : ℕ} [NeZero n] (f : 𝓞 K →+* ZMod n) :
    Ideal.absNorm (RingHom.ker f) = n := by
  have hf : Function.Surjective f := by
    intro a
    exact ⟨a.val, (map_natCast f a.val).trans (ZMod.natCast_zmod_val a)⟩
  rw [reduction_norm f hf, Nat.card_eq_fintype_card, ZMod.card]

variable {p s : ℕ} [Fact p.Prime]

theorem witt_kernel_norm (f : 𝓞 K →+* TruncatedWittVector p s (ZMod p)) :
    Ideal.absNorm (RingHom.ker f) = p^s := by
  let e := TruncatedWittVector.zmodEquivTrunc p s
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨b,rfl⟩ := e.surjective a
    refine ⟨b.val, ?_⟩
    rw [map_natCast]
    exact (map_natCast e b.val).symm.trans (congrArg e (ZMod.natCast_zmod_val b))
  rw [reduction_norm f hf, Nat.card_eq_fintype_card, TruncatedWittVector.card_zmod]

omit [NumberField K] in
theorem witt_kernel_gap (f : 𝓞 K →+* TruncatedWittVector p s (ZMod p))
    (b : TruncatedWittVector p s (ZMod p) →+* ZMod p) (hs : 1 < s) :
    (p : 𝓞 K) ∈ RingHom.ker (b.comp f) ∧ (p : 𝓞 K) ∉ RingHom.ker f := by
  constructor
  · rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  · intro h
    rw [RingHom.mem_ker, map_natCast] at h
    exact hs.ne (TruncatedWittVector.eq_of_le_of_cast_pow_eq_zero p s (ZMod p) 1 hs.le
      (by rw [pow_one, h]))

end FormalDerivative.Szpiro.FieldProfile.Line
