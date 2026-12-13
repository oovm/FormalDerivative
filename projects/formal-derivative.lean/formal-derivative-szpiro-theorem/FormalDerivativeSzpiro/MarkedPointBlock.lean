import FormalDerivativeSzpiro.MarkedPointLift

/-! An inconsistent characteristic-zero row forces a high-weight
pairing for every admissible splitting scale beyond a fixed prime bound. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial NumberField

variable {K I J B S V : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]
variable [Fintype V] [Fintype B] [DecidableEq B] {n d m : ℕ}

def pointObstruction (ι : S → V) (d m : ℕ) (z : Fin n → V → 𝓞 K)
    (idx : J → Fin n) (u : J → I → 𝓞 K) (t : Fin n) (v : B → I → 𝓞 K) (e : B) : Prop :=
  ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
    Function.Injective (fun j => f ∘ z j) →
    ∀ c : Fin n → S → WittVector p (ZMod p), (∀ j i, f (z j (ι i)) = (c j i).coeff 0) →
    ∀ (G : I → MvPolynomial (S × ℕ) (ZMod p)) (s D R L : ℕ),
    D < (d+1)*p^s → L + (p^s*m + Fintype.card V * (p^s-1)) ≤ R →
    (∀ i, slotCap (fun r => p^r.2) D (G i)) →
    (∀ j, slotHigh (fun r => p^r.2) R (slotShift (c (idx j)) (centerForm f G (u j)))) →
    (∀ b, slotHigh (fun r => p^r.2) 0 (slotShift (c t)
      (centerForm f G (v b) - C (if e = b then 1 else 0)))) →
    ∃ j, centerHit f G (u j) (c (idx j)) R L

theorem point_block (ι : S → V) {z : Fin n → V → 𝓞 K} (idx : J → Fin n)
    {u : J → I → 𝓞 K} (t : Fin n) {v : B → I → 𝓞 K} {e : B}
    (hno : ¬ pointRow (algebraMap (𝓞 K) K) d (m+1)
      (fun j i => (z (idx j) i : K)) u (fun i => (z t i : K)) v e) :
    pointObstruction ι d m z idx u t v e := by
  classical
  have hcut : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p),
      N < p → ¬ pointRow f d (m+1) (fun j => f ∘ z (idx j)) u (f ∘ z t) v e := by
    by_contra! h
    exact hno (point_row_lift (z := z ∘ idx) (t := z t) h)
  obtain ⟨N,hN⟩ := hcut
  refine ⟨max N n,?_⟩
  intro p hp f hbig hz c h0 G s D R L hD hL hg hh ht
  let M := p^s*m + Fintype.card V * (p^s-1) + 1
  have hb : L + M ≤ R+1 := by unfold M; omega
  rcases point_row_or_hit hz (by omega) c ι h0 idx u t v e G hg hh ht hb with hr|hit
  · exact (hN p f (by omega) (point_row_contract hD (Nat.lt_succ_self _) hr)).elim
  · exact hit

end FormalDerivative.Szpiro.FieldProfile.Line
