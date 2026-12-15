import FormalDerivativeCollatz.CoupledRelayClock
import FormalDerivativeCollatz.CoupledOctaveSigned

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem adjacent_cut {a b : ℕ} (hab : a ≤ b) (ha : ¬ HitsOne a) (hb : HitsOne b) :
    ∃ n, a ≤ n ∧ n < b ∧ ¬ HitsOne n ∧ HitsOne (n+1) := by
  induction b,hab using Nat.le_induction with
  | base => exact (ha hb).elim
  | succ b hab ih =>
    by_cases h : HitsOne b
    · obtain ⟨n,hl,hu,hn⟩ := ih h
      exact ⟨n,hl,by omega,hn⟩
    · exact ⟨b,hab,by omega,h,hb⟩

theorem octave_cut {x : ℕ} (hx : x%2 = 1) (hr : Octave HitsOne x) :
    ¬ HitsOne (6*x+1) ∧ HitsOne (6*x+2) := by
  have h := (octave_jump hit_invariant hx).mp hr
  rw [pairJump,show 3*(2*x) = 6*x by omega] at h
  by_cases ha : HitsOne (6*x+1) <;> by_cases hb : HitsOne (6*x+2) <;>
    norm_num [orbitBit,ha,hb] at h <;> exact ⟨ha,hb⟩

theorem relay_adjacent_cut {n : ℕ} (h₁ : ¬ HitsOne (n+1)) (h₂ : HitsOne (n+2))
    (hn : n%3 = 0) (q h : ℕ) :
    ∃ u, 2^(7*q+h)*n < 3^q*u ∧ 3^q*(u+1) ≤ 2^(7*q+h)*(n+2) ∧
      ¬ HitsOne u ∧ HitsOne (u+1) := by
  obtain ⟨x,hx,hx',ex⟩ := relay_representative q h n (by omega)
  obtain ⟨y,hy,hy',ey⟩ := relay_representative q h (n+1) (by omega)
  have mx : ¬ HitsOne x := (orbitBit_eq_iff.mp ex).mpr h₁
  have my : HitsOne y := by
    by_contra hm
    exact ((orbitBit_eq_iff.mp ey).mp hm) h₂
  obtain ⟨u,ha,hb,hc⟩ := adjacent_cut (hx'.trans hy.le) mx my
  refine ⟨u,?_,?_,hc⟩
  · have ht := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^q)).mp
      (show relayCut q h n < u from hx.trans_le ha)
    rwa [pow_add,mul_assoc,mul_comm (3^q)]
  · have ht := (Nat.le_div_iff_mul_le (by positivity : 0 < 3^q)).mp
      (show u+1 ≤ relayCut q h (n+2) from Nat.le_trans hb hy')
    rwa [pow_add,mul_assoc,mul_comm (3^q)]

theorem octave_cut_all {x : ℕ} (hx : x%2 = 1) (hr : Octave HitsOne x)
    {M : ℕ} (hm : x ≤ M) :
    ∃ n, 6*M < n ∧ n ≤ 3600000*M ∧ ∀ q h : ℕ,
      ∃ u, 2^(7*q+h)*n < 3^q*u ∧ 3^q*(u+1) ≤ 2^(7*q+h)*(n+2) ∧
        ¬ HitsOne u ∧ HitsOne (u+1) := by
  obtain ⟨y,hl,hu,ho,hy⟩ := crossing_octave hit_invariant hx hr hm
  obtain ⟨h₁,h₂⟩ := octave_cut ho hy
  exact ⟨6*y,by omega,by omega,relay_adjacent_cut h₁ h₂ (by omega)⟩

end FormalDerivativeCollatz.Coupling
