import FormalDerivativeRiemann.DedekindSplittingObstruction
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# 整数环到素域的环同态恰好计数一次素理想
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Ideal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable (K : Type*) [Field K] [NumberField K]

theorem linearPrimes_iff_prime_norm {p : ℕ} (hp : p.Prime) (P : PrimeIdeal K) :
    P ∈ linearPrimes K p ↔ absNorm P.val = p := by
  refine ⟨fun h => (degreeOne_norm K (Finset.mem_filter.mp h).1).trans
    (Finset.mem_filter.mp h).2, ?_⟩
  intro h
  have hq := rationalBase_prime P
  have hd : rationalBase P ∣ p := by
    rw [← h]
    exact Int.absNorm_under_dvd_absNorm P.val
  have he := (Nat.dvd_prime hp).mp hd |>.resolve_left hq.ne_one
  have hf := (rationalBase_pow P).trans h
  rw [he] at hf
  exact (mem_linearPrimes K p P).mpr
    ⟨(pow_right_strictMono₀ hp.one_lt).injective (hf.trans (pow_one p).symm), he⟩

theorem reduction_ker_norm {p : ℕ} (f : 𝓞 K →+* ZMod p) :
    absNorm (RingHom.ker f) = p := by
  rw [Ideal.absNorm_apply]
  exact (Nat.card_congr (RingHom.quotientKerEquivOfSurjective
    (ZMod.ringHom_surjective f)).toEquiv).trans (Nat.card_zmod p)

theorem reduction_ker_injective (p : ℕ) :
    Function.Injective (fun f : 𝓞 K →+* ZMod p => RingHom.ker f) := by
  intro f g he
  change RingHom.ker f = RingHom.ker g at he
  ext x
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (f x)
  have hx : x - (a : 𝓞 K) ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_intCast, ha, sub_self]
  rw [he, RingHom.mem_ker, map_sub, map_intCast, ha, sub_eq_zero] at hx
  exact hx.symm

noncomputable def reductionPrime {p : ℕ} (hp : p.Prime) (f : 𝓞 K →+* ZMod p) :
    ↥(linearPrimes K p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hn : RingHom.ker f ≠ ⊥ := by
    intro he
    have h := reduction_ker_norm K f
    rw [he, Ideal.absNorm_bot] at h
    exact hp.ne_zero h.symm
  let P : PrimeIdeal K := ⟨RingHom.ker f, Ideal.prime_of_isPrime hn (RingHom.ker_isPrime f)⟩
  exact ⟨P, (linearPrimes_iff_prime_norm K hp P).mpr (reduction_ker_norm K f)⟩

theorem reductionPrime_bijective {p : ℕ} (hp : p.Prime) :
    Function.Bijective (reductionPrime K hp) := by
  refine ⟨fun f g he => reduction_ker_injective K p
    (congrArg (fun P : ↥(linearPrimes K p) => P.val.val) he), ?_⟩
  intro P
  have hc : absNorm P.val.val = p := (linearPrimes_iff_prime_norm K hp P.val).mp P.property
  rw [Ideal.absNorm_apply] at hc
  have hcard : Nat.card (𝓞 K ⧸ P.val.val) = p := hc
  have : Finite (𝓞 K ⧸ P.val.val) := Nat.finite_of_card_ne_zero (hcard.trans_ne hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 K ⧸ P.val.val)
  let e := (ZMod.ringEquivOfPrime (𝓞 K ⧸ P.val.val) hp
    (by rwa [← Nat.card_eq_fintype_card])).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk P.val.val)
  refine ⟨f, Subtype.ext (Subtype.ext ?_)⟩
  change RingHom.ker f = P.val.val
  ext x
  rw [RingHom.mem_ker]
  change e (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]

noncomputable def reductionEquiv {p : ℕ} (hp : p.Prime) :
    (𝓞 K →+* ZMod p) ≃ ↥(linearPrimes K p) :=
  Equiv.ofBijective _ (reductionPrime_bijective K hp)

theorem linearMultiplicity_eq_reductions {p : ℕ} (hp : p.Prime) :
    linearMultiplicity K p = Nat.card (𝓞 K →+* ZMod p) := by
  rw [Nat.card_congr (reductionEquiv K hp), Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

end FormalDerivativeRiemann.Dedekind
