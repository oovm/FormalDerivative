import FormalDerivativeCollatz.CoupledRootTower

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- Before step four the efficient tail has not yet reached the main
path. A competing cut must therefore start at least eight times as high. -/
theorem ShadowSharp.early_cut {n t c v s e : ℕ} (hs : ShadowSharp n t c)
    (hn : 3 ∣ n) (hv : v < n) (he : shortcut^[s] v = shortcut^[t] n)
    (hr : oddSteps s v = oddSteps t n+e) (ht : t < 4) :
    2^e*(8*n+1) ≤ 3^e*(v+1) := by
  have hpos : 0 < e := by
    by_contra! h
    exact hv.not_ge (hs.minimum he (by omega))
  obtain ⟨p,l,rfl,hp,hpe,hw⟩ := cut_at_odd hpos (show e ≤ oddSteps s v by omega)
  rw [oddSteps_concat,hp] at hr
  rw [add_comm p,iterate_add_apply] at he
  obtain ⟨j,d,rfl,hd,hc,hq,_,hm⟩ := hs.spacing (by omega) he (by omega)
  have hu : d ≤ 5*2^j := by rw [mul_add] at hq; omega
  have hh := hc.trans (hs.transport (by omega)).2.symm
  have hj : 3 ≤ j := by
    by_contra! h
    obtain ⟨rfl,rfl⟩ := root_phase hn hw hq hd hu hh (by omega)
    rw [iterate_succ_apply shadowNext (t+1),show shadowNext 18 = 9 by decide] at hh
    exact ht.not_ge ((nine_delay t).mp hh)
  have h8 : 8 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have h₁ := (Nat.mul_le_mul_right n h8).trans hm
  have h₂ := (surplus_growth p v).1
  rw [hp] at h₂
  exact (Nat.mul_le_mul_left _ (show 8*n+1 ≤ shortcut^[p] v+1 by omega)).trans h₂

theorem root_earlier_gap {n t u s E w : ℕ} (hn : 3 ∣ n) (hd : 16 ∣ n+5)
    (he : 4 ≤ E) (hw : 4*n+3 = 3^E*w) (ht : t < 4) (hu : u < n)
    (hm : shortcut^[s] u = shortcut^[t] n) (hr : oddSteps s u ≤ oddSteps t n+E) :
    2*(2^E*w-1) < u := by
  have h8 : 8^1 ∣ n+5 := by rw [pow_one]; omega
  obtain ⟨_,_,hs⟩ := shadow_prefix h8 (show t ≤ 3*1 by omega)
  have hh : oddSteps t n < oddSteps s u := lt_of_not_ge fun h => hu.not_ge (hs.minimum hm h)
  obtain ⟨e,hq⟩ := Nat.exists_eq_add_of_le hh.le
  have ha := hs.early_cut hn hu hm hq ht
  have hb : 2^E*(8*n+1) ≤ 3^E*(u+1) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ E by omega)
    rw [pow_add 2,pow_add 3,mul_comm (2^e),mul_comm (3^e),mul_assoc,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) ha
  have hd' : 5*2^E < 3^E := by
    clear hw hr hb
    induction E,he using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ 2,pow_succ 3]; omega
  have hc : 3^E*(2*(2^E*w)) = 2^E*(8*n+1) + 5*2^E := by
    calc
      _ = 2^E*(2*(3^E*w)) := by ring
      _ = _ := by rw [← hw]; ring
  have hg : 2*(2^E*w) < u+1+1 := by
    refine Nat.lt_of_mul_lt_mul_left (show 3^E*(2*(2^E*w)) < 3^E*(u+1+1) from ?_)
    rw [hc,Nat.mul_succ (3^E) (u+1)]
    omega
  have := (root_gain he hw).2.2
  omega

end FormalDerivativeCollatz.Coupling
