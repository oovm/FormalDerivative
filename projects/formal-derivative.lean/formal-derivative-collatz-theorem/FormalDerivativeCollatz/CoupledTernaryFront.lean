import FormalDerivativeCollatz.CoupledTernaryUnit

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- 恰有指定奇步数的最短到达时间。有正奇步数时只对三的非倍数使用。 -/
noncomputable def arrivalTime (z b : ℕ) : ℕ :=
  sInf {s : ℕ | Arrival z s b}

theorem Arrival.time_le {z s b : ℕ} (h : Arrival z s b) : arrivalTime z b ≤ s :=
  Nat.sInf_le (s := {t : ℕ | Arrival z t b}) h

theorem arrivalTime_spec {z : ℕ} (hz : z%3 ≠ 0) (b : ℕ) :
    Arrival z (arrivalTime z b) b := by
  obtain ⟨s, _, hs⟩ := arrival_exists_unit hz b
  exact Nat.sInf_mem (s := {t : ℕ | Arrival z t b}) ⟨s, hs⟩

theorem arrival_iff_time {z s b : ℕ} (hz : z%3 ≠ 0) :
    Arrival z s b ↔ arrivalTime z b ≤ s :=
  ⟨Arrival.time_le, (arrivalTime_spec hz b).extend⟩

theorem arrivalTime_bounds {z : ℕ} (hz : z%3 ≠ 0) (b : ℕ) :
    b ≤ arrivalTime z b ∧ arrivalTime z b ≤ 4*b := by
  obtain ⟨s, hs, ha⟩ := arrival_exists_unit hz b
  obtain ⟨v, _, _, ho⟩ := arrivalTime_spec hz b
  exact ⟨ho.ge.trans (prefix_odds_le _ _), ha.time_le.trans hs⟩

theorem arrivalTime_slope {z b c : ℕ} (hz : z%3 ≠ 0) (hc : c ≤ b) :
    arrivalTime z c + (b-c) ≤ arrivalTime z b := by
  obtain ⟨s, hs, h⟩ := (arrivalTime_spec hz b).trim hc
  exact (Nat.add_le_add_right h.time_le _).trans hs

theorem arrivalTime_mod {z w b : ℕ} (hz : z%3 ≠ 0) (hw : w%3 ≠ 0)
    (hc : z ≡ w [MOD 3^b]) : arrivalTime z b = arrivalTime w b := by
  have he := fun s => arrival_ternary_iff (s := s) (show 0 < z by omega)
    (show 0 < w by omega) hc
  exact le_antisymm ((he _).mpr (arrivalTime_spec hw b)).time_le
    ((he _).mp (arrivalTime_spec hz b)).time_le

end FormalDerivativeCollatz.Coupling
