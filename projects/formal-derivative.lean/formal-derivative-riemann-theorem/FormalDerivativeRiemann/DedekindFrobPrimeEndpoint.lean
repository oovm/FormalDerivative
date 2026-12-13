import FormalDerivativeRiemann.DedekindFrobGeneratorRecurrence
import FormalDerivativeElementary.NormalWindowSharp

/-! Read a sharp multiplicative interval directly from the Gaussian excess.
The endpoint is an actual prime within the original logarithmic cutoff. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical NNReal
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000

section
variable {L : Type*} [Field L] [NumberField L]

theorem generatorLogWeight_nonneg (g : L ≃ₐ[ℚ] L) (p : ℕ) :
    0 ≤ generatorLogWeight g p :=
  div_nonneg (sum_nonneg fun h _ => (placeLogWeight_mem h p).1) (sameGenerators_pos g).le

/-- The sum has the same endpoint convention as the unconditional fixed-interval theorem. -/
noncomputable def primeEndpointSum (g : L ≃ₐ[ℚ] L) (q : ℝ) (p : ℕ) : ℝ :=
  ∑ k ∈ scaledInterval 1 q (q / (p:ℝ)), generatorLogWeight g k

theorem mem_primeEndpoint {q : ℝ} (hq : 1 < q) {p k : ℕ} (hp : 0 < p) :
    k ∈ scaledInterval 1 q (q / (p:ℝ)) ↔ (p:ℝ) < q*k ∧ k ≤ p := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hq' : 0 < q := zero_lt_one.trans hq
  rw [mem_scaledInterval zero_lt_one hq (div_pos hq' hp'), div_mul_eq_mul_div,
    lt_div_iff₀ hp', one_mul, div_le_iff₀ hp', mul_le_mul_iff_right₀ hq', Nat.cast_le]

end

theorem generatorWindow_prime_endpoint {P : ℚ[X]} (g : P.Gal)
    {v : ℝ≥0} (hv : v ≠ 0) {q Y R A : ℝ} (hq : 1 < q) (ha : 0 ≤ A)
    (h : A < generatorWindowExcess P g v (Real.log q) Y R) :
    ∃ p : ℕ, p.Prime ∧ |Real.log p - Y| ≤ R ∧
      Real.log q / Fintype.card P.Gal + A < primeEndpointSum g q p := by
  have hb := (Real.log_pos hq).le
  have hs := lt_sub_iff_add_lt.mp h
  rw [add_comm] at hs
  obtain ⟨p,hp,hsub⟩ := normalWindow_sample_endpoint (logBandPrimes Y R)
    (fun k : ℕ => Real.log k - Y) (generatorLogWeight g)
    (fun k _ => generatorLogWeight_nonneg g k) hv hb (by positivity) hs
  obtain ⟨hp',hr⟩ := mem_logBandPrimes.mp hp
  refine ⟨p,hp',hr,hsub.trans_le (sum_le_sum_of_subset_of_nonneg ?_
    (fun i _ _ => generatorLogWeight_nonneg g i))⟩
  intro k hk
  obtain ⟨hk',hlo,hhi⟩ := mem_filter.mp hk
  have hkp := (mem_logBandPrimes.mp hk').1
  have hp0 : 0 < (p:ℝ) := Nat.cast_pos.mpr hp'.pos
  have hk0 : 0 < (k:ℝ) := Nat.cast_pos.mpr hkp.pos
  have hq0 := zero_lt_one.trans hq
  rw [mem_primeEndpoint hq hp'.pos, ← Real.log_lt_log_iff hp0 (mul_pos hq0 hk0),
    Real.log_mul hq0.ne' hk0.ne', ← Nat.cast_le (α := ℝ), ← Real.log_le_log_iff hk0 hp0]
  constructor <;> linarith only [hlo,hhi]

/-- Choose a prime endpoint on every scale supporting a separated family.
Only one member of the family is needed, so no shared translation is asserted. -/
theorem generatorIntervalFamily.prime_endpoint {P : ℚ[X]} {g : P.Gal} {v : ℝ≥0}
    {q T κ r β w C : ℝ} (hf : generatorIntervalFamily P g v T κ r (Real.log q) β w C)
    (hv : v ≠ 0) (hq : 1 < q) (hT : 0 < T) (hw : 0 < w) (hr : r ≤ 1/4) :
    ∃ p : ℕ, p.Prime ∧ (1-κ-r)*T ≤ Real.log p ∧ Real.log p ≤ (1+r)*T ∧
      Real.log q / Fintype.card P.Gal + Real.exp (-β*T) < primeEndpointSum g q p := by
  obtain ⟨S,hl,_,_,hS⟩ := hf
  have hne : S.Nonempty := by
    by_contra! hzero
    rw [hzero,card_empty,Nat.cast_zero,mul_zero] at hl
    exact hT.not_ge hl
  obtain ⟨x,hx⟩ := hne
  obtain ⟨hlo,hhi,hex⟩ := hS x hx
  have hrT : r*T ≤ T/4 := by linarith only [mul_le_mul_of_nonneg_right hr hT.le]
  obtain ⟨p,hp,hp',he⟩ := generatorWindow_prime_endpoint g hv hq (Real.exp_pos _).le
    (hex x ⟨le_rfl,le_add_of_nonneg_right hw.le⟩ _ ⟨le_rfl,hrT⟩)
  refine ⟨p,hp,?_,?_,he⟩ <;> linarith only [hlo,hhi,hw,(abs_le.mp hp').1,(abs_le.mp hp').2]

end FormalDerivativeRiemann.Dedekind
