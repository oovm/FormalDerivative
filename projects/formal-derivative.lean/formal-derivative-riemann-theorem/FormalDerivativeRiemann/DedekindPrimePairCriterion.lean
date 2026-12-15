import FormalDerivativeRiemann.DedekindPrimePairCut

/-! No nonprime boundary checks are needed, even for a sequence
of arbitrarily sparse common scales. -/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Filter Finset MeasureTheory FormalDerivativeElementary
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type*} [Field K] [NumberField K]
variable {ρ : ℂ} {b β δ a : ℝ}

def PrimePairBound (K : Type*) [Field K] [NumberField K] (b T D A : ℝ) : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → T-D ≤ Real.log p →
    Real.log p+b < Real.log q → Real.log q ≤ T+D → primePairCut K b p q ≤ A

theorem primePairCut_near_strip_zero (hz : continuedZeta K ρ = 0)
    (hp : 0 < ρ.re) (ht : ρ.re < 1) (hoff : ρ.re ≠ 1/2) (hb : 0 < b)
    (hβ : 1-max ρ.re (1-ρ.re) < β) (hβ' : β < 1/2) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ T-δ*T ≤ Real.log p ∧
      Real.log p+b < Real.log q ∧ Real.log q ≤ T+δ*T ∧
      Real.exp (-β*T) < primePairCut K b p q := by
  filter_upwards [signedDeficit_prime_pair hz hp ht hoff hb hβ hβ' hδ] with T hT
  obtain ⟨p,q,hm,hn,h₁,h₂,h₃,hd⟩ := hT
  exact ⟨p,q,hm,hn,h₁,h₂,h₃,hd.trans_eq (signedDeficit_prime_eq K hm hn hb.le h₂.le)⟩

theorem cutBound_of_primePairs (K : Type*) [Field K] [NumberField K]
    (hb : 0 < b) (hδ : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop, ∀ A : ℝ, 0 ≤ A →
      PrimePairBound K b T (δ*T) A → CutBound K b T (d*T) A := by
  obtain ⟨d,hd,hbr⟩ := prime_log_bracket hb hδ
  refine ⟨d,hd,?_⟩
  filter_upwards [hbr] with T hT
  obtain ⟨p,q,hp,hq,h₁,h₂,h₃,h₄⟩ := hT
  intro A ha h
  apply (cutBound_iff_intervals K hb.le ha).mpr
  intro L U hl hlu hu
  by_contra! hn
  obtain ⟨m,n,hm,hpn,ha',hb',hc',hd'⟩ := signedDeficit_prime_bracket hp hq hb.le
    (h₂.trans hl) hlu.le (hu.trans h₃) (ha.trans_lt hn)
  rw [signedDeficit_prime_eq K hm hpn hb.le hb'.le] at hd'
  exact hn.not_ge (hd'.trans (h m n hm hpn (h₁.trans ha') hb' (hc'.trans h₄)))

theorem critical_line_of_primePairs
    (h : ∀ a ∈ Set.Ioo (0:ℝ) (1/2), ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧
      ∃ᶠ T : ℝ in atTop, PrimePairBound K b T (δ*T) (Real.exp (-a*T)))
    (hz : continuedZeta K ρ = 0) (hp : 0 < ρ.re) (ht : ρ.re < 1) : ρ.re = 1/2 := by
  refine critical_line_of_cutBound ?_ hz hp ht
  intro a ha
  obtain ⟨b,δ,hb,hδ,hf⟩ := h a ha
  obtain ⟨d,hd,hbr⟩ := cutBound_of_primePairs K hb hδ
  exact ⟨b,d,hb,hd,(hf.and_eventually hbr).mono
    (fun T hT => hT.2 _ (Real.exp_pos _).le hT.1)⟩

end FormalDerivativeRiemann.Dedekind
