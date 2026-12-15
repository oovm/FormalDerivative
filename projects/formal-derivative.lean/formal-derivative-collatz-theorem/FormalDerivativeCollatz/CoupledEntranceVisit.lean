import FormalDerivativeCollatz.CoupledEntranceClasses

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem LeastMiss.common_floor {x v : ℕ} (h : LeastMiss x) (hv : 0 < v) {s j : ℕ}
    (he : shortcut^[s] v = shortcut^[j] x) : x ≤ v := by
  by_contra! hl
  have hh := (hits_shortcut v s).mp (h.below v hv hl)
  rw [he] at hh
  exact h.miss ((hits_shortcut x j).mpr hh)

theorem LeastMiss.separated_visit {x t : ℕ} (h : LeastMiss x)
    (hy : shortcut^[t] x % 2^37 = 76570065915) :
    4*x ≤ shortcut^[t] x+1 := by
  let d := shortcut^[t] x / 2^37
  have he : shortcut^[t] x = separatedMain d := by
    have hx := Nat.mod_add_div (shortcut^[t] x) (2^37)
    rw [hy] at hx
    exact hx.symm
  obtain ⟨hv,_,ha,_,_,_,hm⟩ := separated_family d
  have ht : shortcut^[35] (separatedSource d) = shortcut^[37+t] x := by
    rw [iterate_add_apply,he,hm]
  have hl := h.common_floor hv ht
  rw [he]
  omega

theorem LeastMiss.consecutive_visit {x t : ℕ} (h : LeastMiss x)
    (hy : shortcut^[t] x % 2^6 = 15) :
    32*x ≤ 27*shortcut^[t] x+11 := by
  let d := shortcut^[t] x / 2^6
  have he : shortcut^[t] x = 15+2^6*d := by
    have hx := Nat.mod_add_div (shortcut^[t] x) (2^6)
    rw [hy] at hx
    exact hx.symm
  obtain ⟨hv,_,_,_,_,hm⟩ := consecutive_failure d
  have ht : shortcut^[1] (13+2^1*(27*d)) = shortcut^[6+t] x := by
    rw [iterate_add_apply,he,hm]
  have hl := h.common_floor hv ht
  rw [he]
  norm_num at hl ⊢
  omega

theorem LeastMiss.separated_clock {x t p : ℕ} (h : LeastMiss x)
    (hy : shortcut^[t] x % 2^37 = 76570065915) (hp : 32^p ≤ x)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t)) :
    log (4-1/(x:ℝ)) + (t:ℝ)*log 2 ≤ (oddSteps t x:ℝ)*log 3 + joinError p := by
  have hx : 0 < x := h.pos
  have h₁ : (4:ℝ)*x ≤ (shortcut^[t] x:ℝ)+1 := by exact_mod_cast h.separated_visit hy
  have h₂ : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have ht : 0 < (shortcut^[t] x:ℝ) := by exact_mod_cast shortcut_pos_iterate hx t
  have hs : 0 < (4:ℝ)-1/x := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) h₂
    linarith
  have hm : (4:ℝ)-1/x ≤ (shortcut^[t] x:ℝ)/x := by
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
    exact h₁
  have hg := log_le_log hs hm
  rw [log_div (by positivity) (by positivity)] at hg
  have hh := pathError_tail h.pos hi (fun j _ => hp.trans (h.floor j))
  unfold pathError at hh
  linarith only [hh,hg]

end FormalDerivativeCollatz.Coupling
