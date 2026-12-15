import FormalDerivativeRiemann.DedekindDeficitCutCriterion
import FormalDerivativeElementary.LogPrimeBracket

/-! The ends of the surrounding band can themselves be chosen at
prime events. Both primes are rational and need not split in K. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

theorem signedDeficit_prime_bracket {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hb : 0 ≤ b) {L U : ℝ} (hl : Real.log p + b ≤ L) (hlu : L ≤ U) (hu : U ≤ Real.log q)
    (hd : 0 < signedDeficit K b L U) :
    ∃ m n : ℕ, m.Prime ∧ n.Prime ∧ Real.log p ≤ Real.log m ∧ Real.log m + b < Real.log n ∧
      Real.log n ≤ Real.log q ∧ signedDeficit K b L U ≤ signedDeficit K b (Real.log m+b) (Real.log n) := by
  let T := (Real.log p + b + Real.log q)/2
  let D := (Real.log q - (Real.log p + b))/2
  have h₁ : T-D = Real.log p + b := by unfold T D; ring
  have h₂ : T+D = Real.log q := by unfold T D; ring
  obtain ⟨l,he,u,hf,ha,hm,hc,hg⟩ := signedDeficit_events hb (h₁.le.trans hl) hlu
    (hu.trans h₂.ge) hd
  have hs : ∃ m : ℕ, m.Prime ∧ Real.log m+b = l := by
    rcases mem_insert.mp he with h | h
    · exact ⟨p,hp,h₁.symm.trans h.symm⟩
    obtain ⟨m,hp',hm'⟩ := mem_image.mp h
    exact ⟨m,(mem_logBandPrimes.mp hp').1,hm'⟩
  have ht : ∃ n : ℕ, n.Prime ∧ Real.log n = u := by
    rcases mem_insert.mp hf with h | h
    · exact ⟨q,hq,h₂.symm.trans h.symm⟩
    obtain ⟨n,hq',hn'⟩ := mem_image.mp h
    exact ⟨n,(mem_logBandPrimes.mp hq').1,hn'⟩
  obtain ⟨m,hpm,rfl⟩ := hs
  obtain ⟨n,hqn,rfl⟩ := ht
  exact ⟨m,n,hpm,hqn,by linarith only [h₁,ha],hm,hc.trans h₂.le,hg⟩

theorem signedDeficit_prime_pair (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ T-δ*T ≤ Real.log p ∧
      Real.log p + b < Real.log q ∧ Real.log q ≤ T+δ*T ∧
      Real.exp (-β*T) < signedDeficit K b (Real.log p+b) (Real.log q) := by
  obtain ⟨d,hd,hbr⟩ := prime_log_bracket hb hδ
  filter_upwards [hbr,signedDeficit_near_strip_zero hz hp ht hoff hb hβ hβ' hd]
    with T hbr' hT
  obtain ⟨p,q,hp',hq',hl,hpl,hqu,hu⟩ := hbr'
  obtain ⟨L,U,hL,hlu,hU,h⟩ := hT
  obtain ⟨m,n,hm,hn,h₁,h₂,h₃,h₄⟩ := signedDeficit_prime_bracket hp' hq' hb.le
    (hpl.trans hL) hlu.le (hU.trans hqu) ((Real.exp_pos _).trans h)
  exact ⟨m,n,hm,hn,hl.trans h₁,h₂,h₃.trans hu,h.trans_le h₄⟩

end FormalDerivativeRiemann.Dedekind
