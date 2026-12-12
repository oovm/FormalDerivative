import FormalDerivativeSzpiro.MarkedMovingHeight

/-! Simultaneous first-order data in the ring of integers. The freedom
in a congruence class excludes a finite list of degenerate coefficients. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open NumberField Height
open scoped Classical WithZero

variable {K : Type*} [Field K]

open IsDedekindDomain
variable [NumberField K]

theorem crt_square_avoid (T : Finset (Place K)) (y : Place K → 𝓞 K)
    {S : Set K} (hS : S.Finite) :
    ∃ b : K, b ∉ S ∧ (∀ P : Place K, P.valuation K b ≤ 1) ∧
      ∀ P ∈ T, P.valuation K (b - algebraMap (𝓞 K) K (y P)) ≤ WithZero.exp (-2 : ℤ) := by
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal
    (s := T) (fun P => P.asIdeal) (fun _ => 2) (fun P _ => P.prime)
    (fun _ _ _ _ h he => h (HeightOneSpectrum.ext he)) (fun i => y i)
  have hI : (∏ P ∈ T, P.asIdeal ^ 2) ≠ (⊥ : Ideal (𝓞 K)) :=
    Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ P.prime.ne_zero
  obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let f : 𝓞 K → K := fun n => algebraMap (𝓞 K) K (x + n*d)
  have hinj : Function.Injective f := by
    intro i j hij
    exact mul_right_cancel₀ hd0 (add_left_cancel ((IsFractionRing.injective (𝓞 K) K) hij))
  obtain ⟨n, hn⟩ := (hS.preimage hinj.injOn).exists_notMem
  refine ⟨f n, hn, fun P => P.valuation_le_one (x+n*d), fun P hp => ?_⟩
  have hdP : d ∈ P.asIdeal ^ 2 :=
    (Ideal.dvd_iff_le.mp (Finset.dvd_prod_of_mem (fun Q : Place K => Q.asIdeal ^ 2) hp)) hd
  have hm : x+n*d-y P ∈ P.asIdeal ^ 2 := by
    rw [add_sub_right_comm]
    exact (P.asIdeal ^ 2).add_mem (hx P hp) ((P.asIdeal ^ 2).mul_mem_left n hdP)
  unfold f
  rw [← map_sub, P.valuation_of_algebraMap]
  exact (P.intValuation_le_pow_iff_mem _ 2).mpr hm

theorem crt_simple_avoid (T : Finset (Place K)) {S : Set K} (hS : S.Finite) :
    ∃ b : K, b ∉ S ∧ (∀ P : Place K, P.valuation K b ≤ 1) ∧
      ∀ P ∈ T, P.valuation K b = WithZero.exp (-1 : ℤ) := by
  choose y hy using fun P : Place K => P.valuation_exists_uniformizer' K
  obtain ⟨b, hb, hi, hc⟩ := crt_square_avoid T y hS
  refine ⟨b, hb, hi, fun P hp => ?_⟩
  have h := hc P hp
  have hl : WithZero.exp (-2 : ℤ) < P.valuation K (algebraMap (𝓞 K) K (y P)) := by
    rw [hy P, WithZero.exp_lt_exp]
    decide
  exact ((P.valuation K).map_eq_of_sub_lt (h.trans_lt hl)).trans (hy P)

end FormalDerivative.Szpiro.FieldProfile.Line
