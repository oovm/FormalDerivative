import FormalDerivativeCollatz.OrderWord
import FormalDerivativeCollatz.CompanionBarrier

/-! Seven ordinary positions between possible exceptional divisions
suffice to keep the least companion below 7/4. -/
namespace FormalDerivativeCollatz

set_option autoImplicit false
set_option maxHeartbeats 1000000

private noncomputable def ceilingAt (i : ℕ) : ℝ :=
  1 + 3/4 * (2/3:ℝ)^(7-i%8)

private theorem ceilingAt_step (i : ℕ) :
    (2:ℝ)^orderWord i * ceilingAt (i+1) + 1 ≤ 3 * ceilingAt i := by
  have hm : (i+1)%8 = (i%8+1)%8 := by omega
  unfold orderWord ceilingAt
  rw [hm]
  have hi : i%8 < 8 := Nat.mod_lt _ (by decide)
  generalize i%8 = j at *
  have hh := Nat.mod_lt ((i+1).factorization 2) (by decide : 0 < 2)
  generalize (i+1).factorization 2 % 2 = v at *
  interval_cases j <;> norm_num
  interval_cases v <;> norm_num

theorem orderWord_least_companion :
    ∃ c, MinusCompanion orderWord c ∧ (∀ i, 1 ≤ c i ∧ c i ≤ 7/4) ∧
      (∀ d, MinusCompanion orderWord d → ∀ i, c i ≤ d i) ∧
      ∀ i r : ℕ, 4 ≤ r → 1 ≤ (3^r:ℝ)^2 * |c i - c (i+r)| := by
  obtain ⟨c,hc,hb,hmin⟩ := companion_of_barrier
    (fun i => by unfold ceilingAt; positivity) ceilingAt_step
  have hu (i : ℕ) : c i ≤ 7/4 := by
    apply (hb i).trans
    unfold ceilingAt
    have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (2:ℝ)/3 ≤ 1) (n := 7-i%8)
    linarith
  refine ⟨c,hc,fun i => ⟨hc.one_le orderWord_pos i,hu i⟩,hmin,?_⟩
  intro i r hr
  exact hc.fourfold_gap orderWord_pos hu (by omega) (orderWord_mismatch i r hr)

end FormalDerivativeCollatz
