import FormalDerivativeCollatz.CoupledShadowRate

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A first meeting at a specified lag requires a linearly growing
number of extra odd inputs, irrespective of the height of either path. -/
theorem shadow_first_linear {n k t v s e : ℕ} (hd : 8^k ∣ n+5) (ht : t ≤ 3*k)
    (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v = oddSteps t n + e)
    (hf : ∀ i < t, shortcut^[s-t+i] v ≠ shortcut^[i] n) :
    t < 51*e ∧ s < t+2*e := by
  obtain ⟨c,hc,hs⟩ := shadow_prefix hd ht
  obtain ⟨p,j,d,hq,hp,_,hj,hl,h₅,_,_,ha,hb⟩ := hs.surplus hv he hr
  have hje : j < e := by
    have hh : 3^e ≤ 2^(2*e) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hj.trans_le hh)
    omega
  refine ⟨?_,by omega⟩
  by_cases hzero : t = 0
  · omega
  obtain ⟨hm,hh⟩ := hs.transport (by omega)
  have hn : 2^t ∣ n+5 := by
    apply (((by decide : Nat.Coprime 2 3).pow_left t).pow_right (oddSteps t n)).dvd_of_dvd_mul_left
    rw [← hm]
    exact dvd_mul_right _ _
  have hm' : ∀ i < t, shadowNext^[i+j] d ≠ shadowNext^[i] 5 := by
    obtain ⟨hd',hw⟩ := shadow_sum_tail (by omega : 0 < d) hb j (by omega)
    rw [Nat.add_sub_cancel] at hw
    have ha' := ha.trans hh.symm
    rw [iterate_add_apply] at ha'
    have he' := he
    rw [hq,add_comm p,iterate_add_apply,iterate_add_apply] at he'
    intro i hi hi'
    rw [iterate_add_apply] at hi'
    apply hf i hi
    rw [show s-t+i = i+(j+p) by omega,iterate_add_apply,iterate_add_apply]
    exact (shadow_meet_iff hd' (by decide : 0 < 5) hw hn he' ha' i hi.le).mpr hi'
  have hg := shadow_outside_growth (by omega : 0 < d) hb
    (shadow_before (by omega : 0 < t) (ha.trans hh.symm) hm')
  have ho : oddSteps (t+j) (shortcut^[p] v) = oddSteps t n := by
    rw [hq,oddSteps_concat,hp] at hr
    omega
  rw [ho,ha] at hg
  have hbound : 26^oddSteps t n ≤ 9^oddSteps t n*2^(t+j+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 5)
    rw [pow_succ 2,← mul_assoc, mul_assoc _ 2 5]
    exact ((Nat.mul_le_mul_left _ h₅).trans hg).trans (Nat.mul_le_mul_left _ (by omega))
  exact (shadow_log_bound (shadow_rate hd ht) hbound).trans_le (by omega)

/-- Every meeting, even if recorded very late, has the same-lag witness
in a window depending only on the surplus. -/
theorem shadow_linear_window {n k t v s e : ℕ} (hd : 8^k ∣ n+5) (ht : t ≤ 3*k)
    (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v = oddSteps t n + e) :
    ∃ l i : ℕ, s = l+t ∧ l < 2*e ∧ i ≤ t ∧ i < 51*e ∧
      shortcut^[l+i] v = shortcut^[i] n ∧ oddSteps (l+i) v = oddSteps i n+e := by
  obtain ⟨_,_,hs⟩ := shadow_prefix hd ht
  obtain ⟨p,j,_,hq,_,_,_,hl,_⟩ := hs.surplus hv he hr
  let l := p+j
  have hst : s = l+t := by unfold l; omega
  have hex : ∃ i, shortcut^[l+i] v = shortcut^[i] n := ⟨t,hst ▸ he⟩
  let i := Nat.find hex
  have hi : i ≤ t := Nat.find_min' hex (hst ▸ he)
  have hm : shortcut^[l+i] v = shortcut^[i] n := Nat.find_spec hex
  have ho : oddSteps (l+i) v = oddSteps i n+e := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hi
    rw [hst,ha,← add_assoc,oddSteps_concat,oddSteps_concat n i,hm] at hr
    omega
  have hh := shadow_first_linear hd (hi.trans ht) hv hm ho (by
    rw [Nat.add_sub_cancel]
    exact fun u hu => Nat.find_min hex hu)
  exact ⟨l,i,hst,hl,hi,hh.1,hm,ho⟩

end FormalDerivativeCollatz.Coupling
