import FormalDerivativeSzpiro.MarkedChannelCurve
import FormalDerivativeSzpiro.MarkedCenterHit
import FormalDerivativeSzpiro.MarkedSlotNodes

/-! An inconsistent identity row forces a surviving coefficient
on a tested difference, even with many tests at a single node. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField

variable {K I J B : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]
variable [Fintype B] [DecidableEq B]
variable {n d m : ℕ} {z : Fin n → 𝓞 K} {u : J → I → 𝓞 K} {v : B → I → 𝓞 K} {e : B}

def channelObstruction (S : Type*) (d m : ℕ) (z : Fin n → 𝓞 K) (idx : J → Fin n)
    (u : J → I → 𝓞 K) (t : Fin n) (v : B → I → 𝓞 K) (e : B) : Prop :=
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
      ∀ (c : Fin n → S → WittVector p (ZMod p)) (b : S → (ZMod p)[X]),
      (∀ j i, eval (f (z j)) (b i) = (c j i).coeff 0) →
      ∀ (w : S × ℕ → ℕ), (∀ i, (b i).natDegree ≤ w (i,0)) → (∀ i k, p^(k+1) ≤ w (i,k+1)) →
      ∀ (G : I → MvPolynomial (S × ℕ) (ZMod p)) (s D R L : ℕ),
      D < (d+1)*p^s → L + m*p^s ≤ R+1 → (∀ i, slotCap w D (G i)) →
      (∀ j, slotHigh (fun i => p^i.2) R (slotShift (c (idx j)) (centerForm f G (u j)))) →
      (∀ r, slotHigh (fun i => p^i.2) 0 (slotShift (c t)
        (centerForm f G (v r) - MvPolynomial.C (if e = r then 1 else 0)))) →
      ∃ j, centerHit f G (u j) (c (idx j)) R L

theorem channel_block (S : Type*) (idx : J → Fin n) (t : Fin n)
    (hz : Function.Injective z)
    (hno : ¬ channelRow (algebraMap (𝓞 K) K) d m (z ∘ idx) u (z t) v e) :
    channelObstruction S d m z idx u t v e := by
  classical
  have hcut : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p),
      N < p → ¬ channelRow f d m (z ∘ idx) u (z t) v e := by
    by_contra! h
    exact hno (channel_lift h)
  obtain ⟨N,hN⟩ := hcut
  obtain ⟨M,hM⟩ := slot_node_cutoff hz
  refine ⟨max (max N M) n,?_⟩
  intro p hp f hbig c b hb w hw0 hw G s D R L hD hL hG hh ht
  obtain ⟨a,ha,h0,hs⟩ := slot_interpolate (c := c) (b := b) (hM p f (by omega)) (by omega) hb
  have hw' (i : S × ℕ) : ((a i.1).coeff i.2).natDegree ≤ w i := by
    rcases i with ⟨i,_|k⟩
    · change ((a i).coeff 0).natDegree ≤ w (i,0)
      rw [h0]
      exact hw0 i
    · exact (hs i k).trans (hw i k)
  by_contra! hbad
  apply hN p f (by omega)
  apply channel_contract hD
  refine channel_curve_row (c := c ∘ idx) (a := a) (fun j => ha (idx j)) (ha t)
    hw' hG hh ht (fun j => ?_) hL
  by_contra hl
  exact hbad j (center_hit_of_loss (hh j) hl)

end FormalDerivative.Szpiro.FieldProfile.Line
