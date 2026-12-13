import FormalDerivativeSzpiro.MarkedRowChannel
import FormalDerivativeSzpiro.MarkedCenterCurve

/-! The same interpolating curve reads every entry of the target row.
Only the difference tests require higher order contact. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial

variable {A I J S K B : Type*} [CommRing A] [Field K] [Fintype I] [DecidableEq B]
variable {p : ℕ} [Fact p.Prime] {f : A →+* K} {a : S → WittVector p K[X]}

theorem channel_slot_value {c : S → WittVector p K} {z r : K} {F : MvPolynomial (S × ℕ) K}
    (ha : ∀ i, WittVector.map (evalRingHom z) (a i) = c i)
    (h : slotHigh (fun i => p^i.2) 0 (slotShift c (F - MvPolynomial.C r))) :
    eval z (slotRead a F) = r := by
  have hv := center_slot_value (F := F - MvPolynomial.C r + 1) ha (by
    rw [add_sub_cancel_right]
    exact h)
  simpa only [map_add,map_one,map_sub,slotRead,MvPolynomial.eval₂Hom_C,eval_add,eval_one,
    eval_sub,eval_C,add_eq_right,sub_eq_zero] using hv

theorem channel_curve_row {z : J → A} {u : J → I → A} {t : A} {v : B → I → A} {e : B}
    {w : S × ℕ → ℕ} {G : I → MvPolynomial (S × ℕ) K} {m D L R : ℕ}
    {c : J → S → WittVector p K} {ct : S → WittVector p K}
    (ha : ∀ j i, WittVector.map (evalRingHom (f (z j))) (a i) = c j i)
    (hat : ∀ i, WittVector.map (evalRingHom (f t)) (a i) = ct i)
    (hw : ∀ i : S × ℕ, ((a i.1).coeff i.2).natDegree ≤ w i)
    (hg : ∀ i, slotCap w D (G i))
    (hh : ∀ j, slotHigh (fun i => p^i.2) R (slotShift (c j) (centerForm f G (u j))))
    (ht : ∀ b, slotHigh (fun i => p^i.2) 0
      (slotShift ct (centerForm f G (v b) - MvPolynomial.C (if e = b then 1 else 0))))
    (hl : ∀ j, slotLossCap (fun i => p^i.2) R L (slotShift (c j) (centerForm f G (u j))))
    (hm : L+m ≤ R+1) : channelRow f D m z u t v e := by
  refine ⟨fun i => slotRead a (G i),fun i => slot_curve_degree (hg i) hw,?_,?_⟩
  · intro j
    have hj := slot_shift_contact (ha j) (hh j) (hl j) hm
    simpa only [centerForm,map_sum,map_mul,slotRead,MvPolynomial.eval₂Hom_C,smul_eq_C_mul]
      using hj
  · intro b
    simpa only [centerForm,map_sum,map_mul,slotRead,MvPolynomial.eval₂Hom_C,eval_finsetSum,
      eval_mul,eval_C] using channel_slot_value hat (ht b)

end FormalDerivative.Szpiro.FieldProfile.Line
