import FormalDerivativeCollatz.CoupledTernaryPhase

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- A boundary can be crossed at most once in a short window. The
    integer turns are allowed to differ between the two observations. -/
theorem ternary_cut_unique {n s t : ℕ} {a c E : ℝ} {p q : ℤ}
    (hst : s ≤ t) (hwin : t-s ≤ n) (hE : E < 1/((2:ℝ)^n+1))
    (hs : a - s*log 2 ≤ c + p*log 3 ∧ c + p*log 3 ≤ a - s*log 2 + E)
    (ht : a - t*log 2 ≤ c + q*log 3 ∧ c + q*log 3 ≤ a - t*log 2 + E) :
    s = t := by
  by_contra hne
  have hlo := ternary_turn_gap (show 0 < t-s by omega) (p-q)
  have he : E < 1 / ((2:ℝ)^(t-s)+1) := hE.trans_le
    (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hwin) _))
  have hh := he.trans_le hlo
  rw [Nat.cast_sub hst, Int.cast_sub] at hh
  exact (not_le_of_gt hh) (abs_le.mpr (by constructor <;> linarith))

/-- The actual path error, not a free change of phase, determines
    whether the reading can cross a specified threshold. -/
theorem ternary_crossing_count {x H N n : ℕ} {c : ℝ}
    (hx : 0 < x) (hH : 0 < H) (hh : ∀ j < N, H ≤ shortcut^[j] x)
    (he : (N:ℝ)/(3*H) < 1/((2:ℝ)^n+1))
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ N) (hw : t-s ≤ n)
    (hc : ∀ i ∈ ({s,t} : Finset ℕ), ∃ p : ℤ, log x - i*log 2 ≤ c + p*log 3 ∧
      c + p*log 3 ≤ log (shortcut^[i] x) - oddSteps i x * log 3) :
    s = t := by
  have aux (i : ℕ) (hi : i ≤ N) (him : i ∈ ({s,t} : Finset ℕ)) :
      ∃ p : ℤ, log x - i*log 2 ≤ c + p*log 3 ∧
        c + p*log 3 ≤ log x - i*log 2 + (N:ℝ)/(3*H) := by
    obtain ⟨p,h₁,h₂⟩ := hc i him
    obtain ⟨u,_,hu,heq⟩ := ternary_drift (t := i) hx hH
      (fun j hj => hh j (hj.trans_le hi))
    have hv : u ≤ (N:ℝ)/(3*H) := hu.trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hi) (by positivity))
    exact ⟨p,h₁,by linarith⟩
  obtain ⟨_,hs⟩ := aux s (hst.trans htn) (by simp)
  obtain ⟨_,ht⟩ := aux t htn (by simp)
  exact ternary_cut_unique hst hw he hs ht

/-- Inside a stretch without observation or prediction errors the next
    state may depend on the true bit: it agrees with deterministic replay. -/
theorem ternary_replay {S A : Type*} (out : S → A → ℕ) (step : S → A → ℕ → S)
    (u v : ℕ → S) (a b : ℕ → A) (e f : ℕ → ℕ) {n : ℕ}
    (h₀ : u 0 = v 0) (ha : ∀ i < n, (a i) = (b i))
    (hu : ∀ i < n, e i = out (u i) ((a i)) ∧
      u (i+1) = step (u i) ((a i)) (e i))
    (hv : ∀ i < n, f i = out (v i) ((b i)) ∧
      v (i+1) = step (v i) ((b i)) (f i)) :
    u n = v n ∧ ∀ i < n, e i = f i := by
  have hstate (i : ℕ) (hi : i ≤ n) : u i = v i := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      rw [(hu i hi).2, (hv i hi).2, (hu i hi).1, (hv i hi).1, ih (by omega), ha i hi]
  refine ⟨hstate n le_rfl, ?_⟩
  intro i hi
  rw [(hu i hi).1, (hv i hi).1, hstate i hi.le, ha i hi]

end FormalDerivativeCollatz.Coupling
