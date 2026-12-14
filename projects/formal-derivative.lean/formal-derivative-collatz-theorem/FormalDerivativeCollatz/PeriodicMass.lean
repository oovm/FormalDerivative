import FormalDerivativeCollatz.CycleVisits

/-! 不需要给每条闭轨道分配一份新的倒数预算。任意两个周期点
都有共同的返回时刻，所以全部正周期点同时满足不合并条件。 -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def Returns (n : ℕ) : Prop := ∃ P : ℕ, 0 < P ∧ IsPeriodicPt shortcut P n

theorem periodic_visits_separated {s : Finset ℕ}
    (hs : ∀ n ∈ s, Returns n) : ShiftSeparated s := by
  intro k y hy z hz he
  obtain ⟨m,hm,hy'⟩ := hs y hy
  obtain ⟨n,hn,hz'⟩ := hs z hz
  have hp : ShiftSeparated {y,z} := by
    apply separated_of_period (Nat.mul_pos hm hn)
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact hy'.mul_const n
    · rw [mem_singleton.mp hu,mul_comm]
      exact hz'.mul_const m
  exact hp k (by simp) (by simp) he

theorem periodic_mass_bound {s : Finset ℕ} (hs : ∀ n ∈ s, Returns n)
    (p : ℕ) (hl : ∀ n ∈ s, 32 ^ p ≤ n) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ 2976 * (31/32 : ℝ) ^ p :=
  separated_reciprocal_bound (periodic_visits_separated hs) p hl

theorem periodic_mass_summable :
    Summable (fun n : {u : ℕ // 0 < u ∧ Returns u} => (n.val : ℝ)⁻¹) := by
  refine summable_of_sum_le (c := 2976) (fun n => by positivity) (fun s => ?_)
  let f := (Subtype.val : {u : ℕ // 0 < u ∧ Returns u} → ℕ)
  have hb := periodic_mass_bound (s := s.image f) (by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact i.property.2) 0 (by
      intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      rw [pow_zero]
      exact i.property.1)
  rw [sum_image (show Injective f from Subtype.val_injective).injOn,pow_zero,mul_one] at hb
  exact hb

end FormalDerivativeCollatz
