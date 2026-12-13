import FormalDerivativeRiemann.DedekindThetaInversion

/-! Apply the self-dual Mellin pair to the continuation defined by the
ideal series. Reflection preserves the distance to the critical line.
Only the last result assumes upper bounds on sparse prime endpoints. -/

namespace FormalDerivativeRiemann.Dedekind

set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K] {s : ℂ}

theorem completedZeta_strip_reflection (hp : 0 < s.re) (ht : s.re < 1) :
    completedZeta K (1 - s) = completedZeta K s :=
  (idealTheta_reciprocity K).reflect hp ht

theorem continuedZeta_strip_zero_iff (hp : 0 < s.re) (ht : s.re < 1) :
    continuedZeta K (1 - s) = 0 ↔ continuedZeta K s = 0 :=
  (idealTheta_reciprocity K).zero_iff hp ht

theorem off_line_pair_rich_primes (hz : continuedZeta K s = 0)
    (hp : 0 < s.re) (ht : s.re < 1) (hoff : s.re ≠ 1/2) :
    (∃ σ : ℂ, (σ = s ∨ σ = 1 - s) ∧ σ.re = max s.re (1 - s.re) ∧
      continuedZeta K σ = 0 ∧ hasPairRichPrimes K σ) ∨
    ∃ τ : ℂ, continuedZeta ℚ τ = 0 ∧ 1/2 < τ.re ∧ τ.re < 1 ∧ hasPairRichPrimes ℚ τ :=
  pair_rich_primes_of_strip_zero (continuedZeta_strip_zero_iff K hp ht) hz hp ht hoff

theorem critical_line_of_endpoint_bounds
    (hc : sparseEndpointCapacity K) (hQ : sparseEndpointCapacity ℚ)
    (hz : continuedZeta K s = 0) (hp : 0 < s.re) (ht : s.re < 1) :
    s.re = 1/2 :=
  (idealTheta_reciprocity K).strip_line hc hQ hz hp ht

end FormalDerivativeRiemann.Dedekind
