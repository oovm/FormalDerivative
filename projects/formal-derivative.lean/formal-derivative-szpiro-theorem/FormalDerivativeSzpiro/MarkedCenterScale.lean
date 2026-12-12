import FormalDerivativeSzpiro.MarkedCenterPair
import FormalDerivativeSzpiro.MarkedSlotRound

/-! On a fixed batch the entire linear excess is paid on a candidate
difference, even if the target imposes only a value. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Filter Height
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {z x y : Fin n → 𝓞 K}

def centerFloor (S : Type*) (z x y : Fin n → 𝓞 K) (C ρ l : ℝ) (T : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
    ∀ (c : Fin n → S → WittVector p (ZMod p)) (b : S → (ZMod p)[X]),
    (∀ j i, eval (f (z j)) (b i) = (c j i).coeff 0) →
    ∀ (w : S × ℕ → ℕ), (∀ i, (b i).natDegree ≤ w (i,0)) → (∀ i k, p^(k+1) ≤ w (i,k+1)) →
    ∀ (G : Fin 2 → MvPolynomial (S × ℕ) (ZMod p)) (t : Fin n) (s D R : ℕ),
    (D:ℝ) ≤ C*T*(p^s : ℕ) → ρ*T*(p^s : ℕ) ≤ (R:ℝ)+1 →
    (∀ i, slotCap w D (G i)) →
    (∀ j, slotHigh (fun i => p^i.2) R
      (slotShift (c j) (centerForm f G ![x j ^ T,-(y j ^ T)]))) →
    slotHigh (fun i => p^i.2) 0 (slotShift (c t) (centerForm f G ![0,y t ^ T] - 1)) →
    ∃ j, centerHit f G ![x j ^ T,-(y j ^ T)] (c j) R ⌊l*T*(p^s : ℕ)⌋₊

theorem center_scale (S : Type*) (hn : 2 ≤ n) {C ρ l : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ l)
    (hgap : 2*C < n*(ρ-l)) (hz : Function.Injective z) (hx : ∀ j, (x j : K) ≠ 0)
    (hr : StrictMono (fun j => logHeight₁ ((y j : K)/(x j : K)))) :
    ∀ᶠ T : ℕ in atTop, centerFloor S z x y C ρ l T := by
  filter_upwards [slot_round_budget hn hc hgap,eventually_gt_atTop 0] with T hround ht
  obtain ⟨d,m,hd,hc',hbound⟩ := hround
  let g := algebraMap (𝓞 K) K
  have hxp (j) : g (x j ^ T) ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero _ (hx j)
  have hrp : Function.Injective (fun j => g (y j ^ T) / g (x j ^ T)) := by
    intro i j he
    change g (y i ^ T) / g (x i ^ T) = g (y j ^ T) / g (x j ^ T) at he
    have hh := congrArg logHeight₁ he
    simp only [map_pow,← div_pow,logHeight₁_pow] at hh
    exact hr.injective (mul_left_cancel₀ (show (T:ℝ) ≠ 0 by positivity) hh)
  have hno := center_pair_no (x := fun i => x i ^ T) (y := fun i => y i ^ T) hn hd hz hxp hrp
  choose N hN using fun t => center_block S id t hz (hno t)
  refine ⟨Finset.univ.sup N,?_⟩
  intro p hp f hbig c b hb w hw0 hw G t s D R hD hR hG hh hv
  have hq : 0 < p^s := pow_pos hp.out.pos _
  have hD' : D < (d+1)*p^s := by
    have he := hD.trans_lt (mul_lt_mul_of_pos_right hc' (show (0:ℝ) < (p^s:ℕ) by positivity))
    exact_mod_cast he
  let L := ⌊l*T*(p^s : ℕ)⌋₊
  have hL : L+(m+1)*p^s ≤ R+1 := by
    by_contra! h
    exact (Nat.floor_le (show 0 ≤ l*T*(p^s : ℕ) by positivity)).not_gt (hbound _ R L hq hR h)
  exact hN t p f ((Finset.le_sup (f := N) (Finset.mem_univ t)).trans_lt hbig)
    c b hb w hw0 hw G s D R L hD' hL hG hh hv

end FormalDerivative.Szpiro.FieldProfile.Line
