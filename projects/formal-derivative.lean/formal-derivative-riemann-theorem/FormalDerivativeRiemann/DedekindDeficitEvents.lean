import FormalDerivativeRiemann.DedekindSignedDeficit
import FormalDerivativeElementary.IntervalEvents

/-! Entry and exit events of the actual rational primes, with all
degree-one multiplicities kept on the same half-open window. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

variable {T D L U : ℝ}

noncomputable def deficitPrimes (b T D : ℝ) : Finset ℕ := logBandPrimes T (D+b)

noncomputable def deficitStarts (b T D : ℝ) : Finset ℝ :=
  insert (T-D) ((deficitPrimes b T D).image (fun p : ℕ => Real.log p + b))

noncomputable def deficitEnds (b T D : ℝ) : Finset ℝ :=
  insert (T+D) ((deficitPrimes b T D).image (fun p : ℕ => Real.log p))

theorem deficitPrime_of_window (hb : 0 ≤ b) {X : ℝ}
    (hx : X ∈ Set.Icc (T-D) (T+D)) {p : ℕ} (hp : p ∈ linearIntervalPrimes b X) :
    p ∈ deficitPrimes b T D := by
  obtain ⟨h,hl,hu⟩ := mem_linearIntervalPrimes.mp hp
  exact mem_logBandPrimes.mpr ⟨h,abs_le.mpr
    ⟨by linarith only [hl,hx.1],by linarith only [hu,hx.2,hb]⟩⟩

private theorem increase_sum (K : Type*) [Field K] [NumberField K] {x y : ℝ}
    (h : linearIntervalPrimes b x ⊆ linearIntervalPrimes b y) :
    linearSharp K b x ≤ linearSharp K b y := by
  refine sum_le_sum_of_subset_of_nonneg h ?_
  intro p hp _
  have hprime := (mem_linearIntervalPrimes.mp hp).1
  have ho : 1 ≤ (p:ℝ) := by exact_mod_cast hprime.one_le
  have hlog := Real.log_nonneg ho
  have hsub := sub_nonneg.mpr ho
  rw [linearLogWeight, ite_eq_left hprime]
  positivity

theorem deficit_falls_between_exits (K : Type*) [Field K] [NumberField K]
    (hb : 0 ≤ b) (T D : ℝ) :
    FallsBetween (fun x => b - linearSharp K b x) (deficitStarts b T D) (T-D) (T+D) := by
  intro x y hx hxy hy he
  refine sub_le_sub_left (increase_sum K ?_) b
  intro p hp
  have hmem := deficitPrime_of_window hb ⟨hx,hxy.trans hy⟩ hp
  obtain ⟨h,hl,hu⟩ := mem_linearIntervalPrimes.mp hp
  refine mem_linearIntervalPrimes.mpr ⟨h,?_,hu.trans_le hxy⟩
  by_contra! hn
  exact he (Real.log p + b) (mem_insert_of_mem (mem_image_of_mem _ hmem))
    ⟨by linarith only [hl],by linarith only [hn]⟩

theorem deficit_rises_between_entries (K : Type*) [Field K] [NumberField K]
    (hb : 0 ≤ b) (T D : ℝ) :
    FallsBetween (fun x => -(b - linearSharp K b x)) (deficitEnds b T D) (T-D) (T+D) := by
  intro x y hx hxy hy he
  refine neg_le_neg (sub_le_sub_left (increase_sum K ?_) b)
  intro p hp
  have hmem := deficitPrime_of_window hb ⟨hx.trans hxy,hy⟩ hp
  obtain ⟨h,hl,hu⟩ := mem_linearIntervalPrimes.mp hp
  refine mem_linearIntervalPrimes.mpr ⟨h,by linarith only [hxy,hl],?_⟩
  by_contra! hn
  exact he (Real.log p) (mem_insert_of_mem (mem_image_of_mem _ hmem)) ⟨hn,hu⟩

theorem signedDeficit_events (hb : 0 ≤ b)
    (hl : T-D ≤ L) (hlu : L ≤ U) (hu : U ≤ T+D) (hp : 0 < signedDeficit K b L U) :
    ∃ l ∈ deficitStarts b T D, ∃ u ∈ deficitEnds b T D,
      T-D ≤ l ∧ l < u ∧ u ≤ T+D ∧ signedDeficit K b L U ≤ signedDeficit K b l u := by
  have hi : IntervalIntegrable (linearSharp K b) volume (T-D) (T+D) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hl.trans (hlu.trans hu))).mpr
      (linearSharp_integrableOn K b T D)
  obtain ⟨l,u,ha,hlt,hb',h₁,h₂,hd⟩ := integral_event_interval
    (deficit_falls_between_exits K hb T D) (deficit_rises_between_entries K hb T D)
    (intervalIntegrable_const.sub hi) hl hlu hu hp
  exact ⟨l,h₁.elim (fun e => e.symm ▸ mem_insert_self _ _) id,
    u,h₂.elim (fun e => e.symm ▸ mem_insert_self _ _) id,ha,hlt,hb',hd⟩

end FormalDerivativeRiemann.Dedekind
