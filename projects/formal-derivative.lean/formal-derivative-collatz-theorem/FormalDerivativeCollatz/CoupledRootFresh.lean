import FormalDerivativeCollatz.CoupledRootDisjoint

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem root_minimum_fresh {n E w : ℕ} (hd : 16 ∣ n+5) (he : 4 ≤ E)
    (hw : 4*n+3 = 3^E*w) :
    FreshMeeting n 4 (2^E*w-1) (E+6) := by
  obtain ⟨hn,_,hv,hp,hm,_⟩ := root_minimum hd he hw
  obtain ⟨_,_,ha⟩ := root_gain he hw
  have ho := (shifted_odd_run E ha).2
  refine ⟨hm,?_⟩
  intro i hi a hₐ he'
  by_cases h : a ≤ E
  · exact False.elim (root_first_four hn hd hv ho i hi a h he')
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show E ≤ a by omega)
  obtain ⟨d,hd'⟩ : ∃ d : ℕ, n = 11+16*d := ⟨n/16,by omega⟩
  rw [add_comm E,iterate_add_apply,hp,hd',show 4*(11+16*d)+2 = 46+64*d by omega] at he'
  obtain ⟨h₁,h₂⟩ := (root_contact d).1.2 i hi b (by omega) he'
  exact ⟨h₁,by omega⟩

theorem root_four_iff {n v s : ℕ} (hd : 16 ∣ n+5) (hn : 3 ∣ n) (hv : v < n) :
    shortcut^[s] v = shortcut^[4] n ∧ oddSteps s v ≤ 7 ↔
      s = 10 ∧ ∃ a : ℕ, n = 1275+1296*a ∧ v = 1007+1024*a := by
  constructor
  · rintro ⟨hm,hr⟩
    obtain ⟨d,hd'⟩ : ∃ d : ℕ, n = 11+16*d := ⟨n/16,by omega⟩
    obtain ⟨hs,ho,_⟩ := root_entry d
    rw [← hd'] at hs ho
    obtain ⟨_,hl,_,hq⟩ := hs.root_four hn hv hm (by omega)
    exact ⟨hl,n/1296,by omega,by omega⟩
  · rintro ⟨rfl,a,rfl,rfl⟩
    have hw : 4*(1275+1296*a)+3 = 3^4*(63+64*a) := by ring
    obtain ⟨_,_,_,_,hm,hr,_⟩ := root_minimum hd (le_refl 4) hw
    rw [show 2^4*(63+64*a)-1 = 1007+1024*a by omega] at hm hr
    exact ⟨hm,hr.le⟩

end FormalDerivativeCollatz.Coupling
