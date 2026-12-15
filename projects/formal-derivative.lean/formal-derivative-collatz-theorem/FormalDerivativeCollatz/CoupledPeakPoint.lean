import FormalDerivativeCollatz.CoupledPeakSpan

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def wordCost (m : ℕ) := m+1+wordExtra m

/-- Spend the extra steps before meeting the prescribed target, so the
    common budget of seven shortcut steps per odd input stays exact. -/
theorem fixed_word_span (A m : ℕ) (f : Fin m → Fin 2) {y : ℕ} (hy : y%3 ≠ 0) :
    ∃ w : ℕ, 0 < w ∧ 3 ∣ w ∧ inputWord m (3^A*w-1) = f ∧
      TimedSpan (7*wordCost m) (wordCost m) y w := by
  obtain ⟨z,hz,h⟩ := six_step_chain hy (wordExtra m)
  obtain ⟨w,hp,hd,hf,hl,hr,he,hc⟩ := word_to_target A m f hz
  have g : TimedSpan (7*(m+1)+wordExtra m) (m+1) z w := by
    refine ⟨hl,hr,?_,?_⟩ <;>
      rw [show 7*(m+1)+wordExtra m+(m+1) = 8*(m+1)+wordExtra m by omega] <;> assumption
  refine ⟨w,hp,hd,hf,?_⟩
  have e := h.comp g
  rw [show 7*(m+1)+wordExtra m+6*wordExtra m = 7*wordCost m by unfold wordCost; omega] at e
  exact e

structure WordPoint (A h q m : ℕ) (f : Fin m → Fin 2) (u : ℕ) : Prop where
  branch : BranchPoint A h q u
  word : inputWord m (shortcut^[A] u) = f
  first : FineFirst (u+1) (A+7*q+h)
  odds : oddSteps (A+7*q+h) (u+1) = q

theorem word_point {A h q m y : ℕ} (f : Fin m → Fin 2)
    (hh : 3 ≤ h) (hq : wordCost m ≤ q) (hy : UnitRelay 7 (q-wordCost m) (2^h) y) :
    ∃ u : ℕ, WordPoint A h q m f u ∧ ordinary^[A+8*wordCost m] (u+1) = y := by
  obtain ⟨w,hp,hd,hf,g⟩ := fixed_word_span A m f hy.unit
  have h₁ : TimedSpan (7*(q-wordCost m)) (q-wordCost m) (2^h) y := by
    refine ⟨hy.lower,hy.upper,?_,?_⟩ <;> rw [← Nat.succ_mul]
    · exact hy.endpoint
    · exact hy.count
  have hs := h₁.comp g
  rw [← mul_add,Nat.add_sub_of_le hq] at hs
  have he : ordinary^[8*q] w = 2^h := by rw [show 8*q = 7*q+q by omega,hs.endpoint]
  have hc : ordinaryOdds (8*q) w = q := by rw [show 8*q = 7*q+q by omega,hs.count]
  let u := 2^A*w-1
  have hu : u+1 = 2^A*w := Nat.sub_add_cancel (show 0 < 2^A*w by positivity)
  have ht : ordinary^[A+8*q] (u+1) = 2^h := by
    rw [hu,add_comm,iterate_add_apply,ordinary_even_run,he]
  have ho : ordinaryOdds (A+8*q) (u+1) = q := by
    rw [hu,ordinaryOdds_concat,ordinary_even_run,even_run_count,zero_add,hc]
  have hr := first_via_power hh (show q ≤ A+8*q by omega) ht ho
  rw [show A+8*q+h-q = A+7*q+h by omega] at hr
  have hb : ByTick w (8*q+h) := by
    have hh' := first_via_power hh (show q ≤ 8*q by omega) he hc
    exact ⟨_,Nat.sub_le _ _,hh'.1.1⟩
  refine ⟨u,⟨⟨w,hu,hd,hp,hs.lower,hs.upper,hb⟩,?_,hr.1,hr.2⟩,?_⟩
  · rw [← (shifted_odd_run A hu).1,Nat.add_sub_cancel] at hf
    exact hf
  · rw [hu,add_comm,iterate_add_apply,ordinary_even_run,
      show 8*wordCost m = 7*wordCost m+wordCost m by omega,g.endpoint]

end FormalDerivativeCollatz.Coupling
