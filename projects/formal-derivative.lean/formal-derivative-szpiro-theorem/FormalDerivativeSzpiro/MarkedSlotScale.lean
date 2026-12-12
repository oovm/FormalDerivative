import FormalDerivativeSzpiro.MarkedSlotNodes

/-! A linear lower bound for the translated excess of slot weight
over ordinary degree. The order of choices is batch, power, prime, jets. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Filter Height

variable {I K : Type*} [Field K] [NumberField K] {n : ℕ} {z x y : Fin n → 𝓞 K}

def slotFloor (I : Type*) (z x y : Fin n → 𝓞 K) (C ρ l : ℝ) (T : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
    ∀ (c : Fin n → I → WittVector p (ZMod p)) (b : I → (ZMod p)[X]),
    (∀ j i, eval (f (z j)) (b i) = (c j i).coeff 0) →
    ∀ (w : I × ℕ → ℕ), (∀ i, (b i).natDegree ≤ w (i,0)) → (∀ i k, p^(k+1) ≤ w (i,k+1)) →
    ∀ (P Q : MvPolynomial (I × ℕ) (ZMod p)) (t : Fin n) (s D R L : ℕ),
    (D:ℝ) ≤ C*T*(p^s : ℕ) → ρ*T*(p^s : ℕ) ≤ (R:ℝ)+1 →
    slotCap w D P → slotCap w D Q →
    slotTests c (fun j => f (x j ^ T)) (fun j => f (y j ^ T)) P Q t
      (slotHigh (fun i => p^i.2) R) →
    slotTests c (fun j => f (x j ^ T)) (fun j => f (y j ^ T)) P Q t
      (slotLossCap (fun i => p^i.2) R L) →
    l*T*(p^s : ℕ) < L

theorem slot_scale_loss (I : Type*) (hn : 2 ≤ n) {C ρ l : ℝ} (hc : 0 ≤ C)
    (hgap : 2*C < n*(ρ-l)) (hz : Function.Injective z) (hx : ∀ j, (x j : K) ≠ 0)
    (hr : StrictMono (fun j => logHeight₁ ((y j : K)/(x j : K)))) :
    ∀ᶠ T : ℕ in atTop, slotFloor I z x y C ρ l T := by
  obtain ⟨M,hM⟩ := slot_node_cutoff hz
  filter_upwards [slot_round_budget hn hc hgap,eventually_gt_atTop 0] with T hround ht
  obtain ⟨d,m,hd,hc',hbound⟩ := hround
  have hxp (j) : ((x j ^ T : 𝓞 K) : K) ≠ 0 := by
    change algebraMap (𝓞 K) K (x j ^ T) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ (hx j)
  have hrp : Function.Injective (fun j => ((y j ^ T : 𝓞 K) : K) / ((x j ^ T : 𝓞 K) : K)) := by
    intro i j he
    let g := algebraMap (𝓞 K) K
    change g (y i ^ T) / g (x i ^ T) = g (y j ^ T) / g (x j ^ T) at he
    have hh := congrArg logHeight₁ he
    simp only [map_pow,← div_pow,logHeight₁_pow] at hh
    exact hr.injective (mul_left_cancel₀ (show (T:ℝ) ≠ 0 by positivity) hh)
  obtain ⟨N,hN⟩ := slot_loss_forced (I := I) (x := fun j => x j ^ T) (y := fun j => y j ^ T)
    hn hd hz hxp hrp
  refine ⟨max N M,?_⟩
  intro p hp f hbig c b hb w hw0 hw P Q t s D R L hD hR hP hQ hjet hL
  have hq : 0 < p^s := pow_pos hp.out.pos _
  have hD' : D < (d+1)*p^s := by
    have he := hD.trans_lt (mul_lt_mul_of_pos_right hc' (show (0:ℝ) < (p^s:ℕ) by positivity))
    exact_mod_cast he
  exact hbound _ R L hq hR (hN p f ((le_max_left _ _).trans_lt hbig)
    (hM p f ((le_max_right _ _).trans_lt hbig)) c b hb w hw0 hw P Q t s D R L hD' hP hQ hjet hL)

end FormalDerivative.Szpiro.FieldProfile.Line
