import FormalDerivativeCollatz.CoupledShadowAlign

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A meeting on a sharp segment is equivalent, along the specified lag,
to the meeting of a small negative orbit with the three-cycle. -/
theorem ShadowSharp.alignment {n t c v s e : ℕ} (hs : ShadowSharp n t c)
    (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v = oddSteps t n+e) :
    ∃ p j d : ℕ, s = p+(t+j) ∧ oddSteps p v = e ∧ e ≤ p ∧
      2^(e+j) < 3^e ∧ p+j < 2*e ∧ 5 ≤ d ∧ d ≤ 5*2^j ∧
      shortcut^[p] v+d = 2^j*(n+5) ∧
      shadowNext^[t+j] d = shadowNext^[t] 5 ∧
      ∀ i ≤ t, shortcut^[p+j+i] v = shortcut^[i] n ↔
        shadowNext^[i+j] d = shadowNext^[i] 5 := by
  obtain ⟨p,j,d,hs',hp,hpe,hj,hl,hd,hu,hq,hc,hb⟩ := hs.surplus hv he hr
  obtain ⟨ha,ht⟩ := hs.transport (by omega)
  have hn : 2^t ∣ n+5 := by
    apply (((by decide : Nat.Coprime 2 3).pow_left t).pow_right (oddSteps t n)).dvd_of_dvd_mul_left
    rw [← ha]
    exact dvd_mul_right _ _
  refine ⟨p,j,d,hs',hp,hpe,hj,hl,hd,hu,hq,hc.trans ht.symm,?_⟩
  obtain ⟨hd',hw⟩ := shadow_sum_tail (by omega : 0 < d) hb j (by omega)
  rw [Nat.add_sub_cancel] at hw
  rw [hs',add_comm p,iterate_add_apply,iterate_add_apply] at he
  rw [iterate_add_apply,← ht] at hc
  intro i hi
  rw [show p+j+i = i+(j+p) by omega,iterate_add_apply,iterate_add_apply,iterate_add_apply]
  exact shadow_meet_iff hd' (by decide : 0 < 5) hw hn he hc i hi

/-- There is a uniform cutoff, using only finitely many negative starts.
No convergence of other negative orbits is assumed. -/
theorem shadow_uniform_cutoff (E : ℕ) :
    ∃ B : ℕ, ∀ n t c v s : ℕ, ShadowSharp n t c → v < n →
      shortcut^[s] v = shortcut^[t] n → oddSteps s v ≤ oddSteps t n + E →
      ∃ l i : ℕ, s = l+t ∧ l < 2*E ∧ i ≤ t ∧ i ≤ B ∧
        shortcut^[l+i] v = shortcut^[i] n := by
  classical
  let S := range (5*2^(2*E)+1)
  refine ⟨S.sup shadowSync,?_⟩
  intro n t c v s hs hv he hr
  have hh : oddSteps t n ≤ oddSteps s v := (lt_of_not_ge fun h => hv.not_ge (hs.minimum he h)).le
  obtain ⟨e,he'⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨p,j,d,hq,_,_,hpow,hl,_,hu,_,hd,ha⟩ := hs.alignment hv he he'
  rw [iterate_add_apply] at hd
  obtain ⟨hi,hm⟩ := shadowSync_spec hd
  have hb : shadowNext^[j] d ≤ 2^j*d := by
    have aux (a : ℕ) : shadowNext^[a] d ≤ 2^a*d := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [iterate_succ_apply',pow_succ',mul_assoc]
        have aux' (b : ℕ) : shadowNext b ≤ 2*b := by unfold shadowNext; split <;> omega
        exact (aux' _).trans (Nat.mul_le_mul_left 2 ih)
    exact aux j
  have hj : j < E := by
    have hh' : 3^e ≤ 2^(2*e) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have : e+j < 2*e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    omega
  have hmem : shadowNext^[j] d ∈ S := by
    apply mem_range.mpr
    have hk := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+j ≤ 2*E by omega)
    have hg := hb.trans (Nat.mul_le_mul_left _ hu)
    rw [mul_left_comm,← pow_add] at hg
    omega
  refine ⟨p+j,_,by omega,by omega,hi,Finset.le_sup (f := shadowSync) hmem,(ha _ hi).mpr ?_⟩
  rwa [iterate_add_apply]

end FormalDerivativeCollatz.Coupling
