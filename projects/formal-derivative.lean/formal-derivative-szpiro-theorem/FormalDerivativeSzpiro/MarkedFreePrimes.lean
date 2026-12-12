import FormalDerivativeSzpiro.MarkedFreePowers

/-! The prime cutoff may depend on the fixed data, including their
power, but is independent of the target, jet scale and chosen reduction. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial Height NumberField Filter
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n d : ℕ} {z x y : Fin n → 𝓞 K}

def freeJetFloor (d : ℕ) (z x y : Fin n → 𝓞 K) : Prop :=
  ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
    ∀ (t : Fin n) (s D : ℕ), pairJets f D z x y (fun _ => p^s) t → (d+1)*p^s ≤ D

theorem free_jet_cutoff (h : ∀ t, ¬ pairJets (algebraMap (𝓞 K) K) d z x y (fun _ => 1) t) :
    freeJetFloor d z x y := by
  have ht (t : Fin n) : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p),
      N < p → ¬ pairJets f d z x y (fun _ => 1) t := by
    by_contra! h'
    exact h t (pair_jet_lift h')
  choose N hN using ht
  refine ⟨Finset.univ.sup N,fun p hp f hbig t s D hs => ?_⟩
  by_contra! hsmall
  have hc := pair_jet_scale_iff f s D z x y (fun _ => 1) t
  simp only [one_mul] at hc
  have hd := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (pow_pos hp.out.pos s)).mpr hsmall)
  obtain ⟨P,Q,hP,hQ,he,hv⟩ := hc.mp hs
  exact hN t p f ((Finset.le_sup (f := N) (Finset.mem_univ t)).trans_lt hbig)
    ⟨P,Q,hP.trans hd,hQ.trans hd,he,hv⟩

theorem free_power_cutoff (hn : 2*d+2 ≤ n) (hz : Function.Injective (fun i => (z i : K)))
    (hx : ∀ i, (x i : K) ≠ 0)
    (hg : ∀ i j, i < j → 32^(d+1) * logHeight₁ ((y i : K)/(x i : K)) <
      logHeight₁ ((y j : K)/(x j : K))) :
    ∀ᶠ T : ℕ in atTop, freeJetFloor d z (fun i => x i ^ T) (fun i => y i ^ T) := by
  filter_upwards [free_power_vanish (r := fun i => (y i : K)/(x i : K)) hn hz hg] with T hT
  apply free_jet_cutoff
  intro t ht
  obtain ⟨P,Q,hP,hQ,he,hv⟩ := pair_value_iff.mp ht
  have hm (i) : P.eval (z i : K) = ((y i : K)/(x i : K))^T * Q.eval (z i : K) := by
    have hi := he i
    rw [map_pow,map_pow] at hi
    rw [div_pow,div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ (hx i)),mul_comm]
    exact hi
  rw [(hT _ _ hP hQ hm).2,eval_zero,mul_zero] at hv
  exact zero_ne_one hv

end FormalDerivative.Szpiro.FieldProfile.Line
