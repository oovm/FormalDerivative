import FormalDerivativeCollatz.CoupledShadowPair

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- On a common time interval with equal terminal values both meetings
occur simultaneously, including the very first aligned meeting. -/
theorem shadow_meet_iff {x y d f t : ℕ} (hd : 0 < d) (hf : 0 < f)
    (hx : 2^t ∣ x+d) (hy : 2^t ∣ y+f)
    (he : shortcut^[t] x = shortcut^[t] y) (hg : shadowNext^[t] d = shadowNext^[t] f)
    (i : ℕ) (hi : i ≤ t) :
    shortcut^[i] x = shortcut^[i] y ↔ shadowNext^[i] d = shadowNext^[i] f := by
  obtain ⟨hp,ha⟩ := shadow_sum_tail hd hx i hi
  obtain ⟨hq,hb⟩ := shadow_sum_tail hf hy i hi
  have hj : t = t-i+i := by omega
  rw [hj,iterate_add_apply,iterate_add_apply] at he hg
  constructor
  · intro hm
    rw [hm] at ha
    have aux {u v w l : ℕ} (hu : 0 < u) (hv : 0 < v)
        (ha' : 2^l ∣ w+u) (hb' : 2^l ∣ w+v)
        (ht : shadowNext^[l] u = shadowNext^[l] v) : u = v := by
      induction l with
      | zero => exact ht
      | succ l ih =>
        obtain ⟨hu',hu₁⟩ := shadow_sum_tail hu ha' l (by omega)
        obtain ⟨hv',hv₁⟩ := shadow_sum_tail hv hb' l (by omega)
        rw [Nat.add_sub_cancel_left,pow_one] at hu₁ hv₁
        obtain ⟨he₁,_⟩ := shadow_sum_step hu' hu₁
        obtain ⟨he₂,_⟩ := shadow_sum_step hv' hv₁
        rw [iterate_succ_apply',iterate_succ_apply'] at ht
        rw [ht,he₂] at he₁
        exact ih ((pow_dvd_pow _ (by omega : l ≤ l+1)).trans ha')
          ((pow_dvd_pow _ (by omega : l ≤ l+1)).trans hb')
          (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) he₁.symm))
    exact aux hp hq ha hb hg
  · intro hm
    rw [hm] at ha
    exact shadow_pair_injective hq ha hb he

noncomputable def shadowSync (x : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, shadowNext^[i] x = shadowNext^[i] 5 then Nat.find h else 0

theorem shadowSync_spec {x t : ℕ} (h : shadowNext^[t] x = shadowNext^[t] 5) :
    shadowSync x ≤ t ∧ shadowNext^[shadowSync x] x = shadowNext^[shadowSync x] 5 := by
  classical
  have hh : ∃ i, shadowNext^[i] x = shadowNext^[i] 5 := ⟨t,h⟩
  unfold shadowSync
  rw [dite_eq_left hh]
  exact ⟨Nat.find_min' hh h,Nat.find_spec hh⟩

end FormalDerivativeCollatz.Coupling
