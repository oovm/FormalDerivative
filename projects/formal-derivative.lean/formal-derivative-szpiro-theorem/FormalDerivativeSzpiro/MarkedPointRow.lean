import FormalDerivativeSzpiro.MarkedPointRead
import FormalDerivativeSzpiro.MarkedCenterHit

/-! A single substitution handles all difference tests and all entries
of the target row. The degree bound is the original weighted bound. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open MvPolynomial
open scoped Classical

variable {A I J B S V K : Type*} [CommRing A] [Field K] [Fintype I] [DecidableEq B]

def pointRow (f : A →+* K) (D m : ℕ) (z : J → V → K) (u : J → I → A)
    (t : V → K) (v : B → I → A) (e : B) : Prop :=
  ∃ P : I → MvPolynomial V K, (∀ i, slotCap (fun _ => 1) D (P i)) ∧
    (∀ j, (∑ i, C (f (u j i)) * P i) ∈ (RingHom.ker (eval (z j))) ^ m) ∧
    ∀ b, ∑ i, f (v b i) * eval t (P i) = if e = b then 1 else 0

theorem point_row_or_hit {n p D R L m : ℕ} [Fact p.Prime] {f : A →+* ZMod p}
    {z : Fin n → V → ZMod p} (hz : Function.Injective z) (hn : n-1 ≤ p)
    (c : Fin n → S → WittVector p (ZMod p)) (ι : S → V)
    (h0 : ∀ t i, z t (ι i) = (c t i).coeff 0)
    (idx : J → Fin n) (u : J → I → A) (t : Fin n) (v : B → I → A) (e : B)
    (G : I → MvPolynomial (S × ℕ) (ZMod p))
    (hg : ∀ i, slotCap (fun r => p^r.2) D (G i))
    (hh : ∀ j, slotHigh (fun r => p^r.2) R (slotShift (c (idx j)) (centerForm f G (u j))))
    (ht : ∀ b, slotHigh (fun r => p^r.2) 0 (slotShift (c t)
      (centerForm f G (v b) - C (if e = b then 1 else 0))))
    (hm : L + m ≤ R+1) :
    pointRow f D m (z ∘ idx) u (z t) v e ∨
      ∃ j, centerHit f G (u j) (c (idx j)) R L := by
  obtain ⟨a,ha,_,hw⟩ := point_slots hz hn c ι h0
  by_cases h : ∀ j, slotLossCap (fun r => p^r.2) R L
      (slotShift (c (idx j)) (centerForm f G (u j)))
  · left
    refine ⟨fun i => pointRead a (G i),fun i => (hg i).substitute hw,?_,?_⟩
    · intro j
      have hj := point_shift_contact (ha (idx j)) (hh j) (h j) hm
      simpa only [centerForm,map_sum,map_mul,pointRead,eval₂Hom_C,Function.comp_apply] using hj
    · intro b
      simpa only [centerForm,map_sum,map_mul,pointRead,eval₂Hom_C,eval_C] using
        point_shift_value (ha t) (ht b)
  · push Not at h
    obtain ⟨j,hj⟩ := h
    exact Or.inr ⟨j,center_hit_of_loss (hh j) hj⟩

end FormalDerivative.Szpiro.FieldProfile.Line
