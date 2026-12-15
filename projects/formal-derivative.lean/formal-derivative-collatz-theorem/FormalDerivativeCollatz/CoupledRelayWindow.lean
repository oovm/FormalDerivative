import FormalDerivativeCollatz.CoupledRelayVisits

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A repeat is harmless until the same input has been used too often.
    The second alternative gives a guaranteed horizon even for periodic paths. -/
def GridWindow (R x t : ℕ) : Prop :=
  AboveUntil x (32^(1024*R)) t ∧ (VisitsAtMost x t (2^(20*R)) ∨ t ≤ 2^(5088*R))

theorem grid_repeat_budget (R : ℕ) :
    (2:ℝ)^(20*R) * joinError (1024*R) ≤ joinError (512*R) := by
  have ha : (31/32:ℝ)^32 ≤ 3/8 := by norm_num
  have hb : (2:ℝ)^20 * (31/32:ℝ)^512 ≤ 1 := by
    rw [show 512 = 32*16 by decide,pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ha 16)
      (by norm_num : (0:ℝ) ≤ 2^20)).trans (by norm_num)
  have hc := pow_le_pow_left₀ (by positivity) hb R
  rw [one_pow,mul_pow,← pow_mul,← pow_mul] at hc
  unfold joinError
  rw [show 1024*R = 512*R + 512*R by omega,pow_add]
  convert mul_le_mul_of_nonneg_right hc
    (by positivity : (0:ℝ) ≤ 3136*(31/32:ℝ)^(512*R)/3) using 1 <;> ring

theorem GridWindow.error {R x t : ℕ} (hw : GridWindow R x t) (hx : 0 < x) :
    pathError x t ≤ joinError (512*R) := by
  rcases hw with ⟨hh,hv|ht⟩
  · have h := visits_error hx hh hv
    push_cast at h
    exact h.trans (grid_repeat_budget _)
  · refine (pathError_high (by positivity) hx hh).trans ?_
    have h : (t:ℝ) ≤ (2:ℝ)^(5088*R) := by exact_mod_cast ht
    have ha : (1:ℝ) ≤ 2^32*(31/32:ℝ)^512 := by
      have hb : (1:ℝ) ≤ 2*(31/32:ℝ)^16 := by norm_num
      have hc := pow_le_pow_left₀ (by norm_num) hb 32
      rw [one_pow,mul_pow,← pow_mul] at hc
      exact hc
    have hb := pow_le_pow_left₀ (by norm_num) ha R
    rw [one_pow,mul_pow,← pow_mul,← pow_mul] at hb
    unfold joinError
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num),show (32:ℝ) = 2^5 by norm_num,
      ← pow_mul,show 5*(1024*R) = 5088*R+32*R by omega,pow_add]
    have h' := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^(5088*R))
    linarith only [h,h',show (0:ℝ) ≤ 2^(5088*R) by positivity]

theorem GridWindow.of_simple {R x t : ℕ} (hh : AboveUntil x (32^(1024*R)) t)
    (hi : Set.InjOn (fun j => shortcut^[j] x) (Set.Iio t)) : GridWindow R x t :=
  ⟨hh,Or.inl (visits_of_simple (show 0 < (2:ℕ)^(20*R) by positivity) hi)⟩

theorem GridWindow.of_hit {R x t : ℕ} (hr : 1 ≤ R) (hh : AboveUntil x (32^(1024*R)) t)
    (hx : HitsOne x) : GridWindow R x t := by
  classical
  unfold HitsOne at hx
  obtain ⟨k,_,_,he,hf⟩ := ordinary_first_hit_counts (Nat.find_spec hx) (fun j hj => Nat.find_min hx hj)
  have hk : t ≤ k := by
    by_contra! h
    have hb := hh k h
    rw [he] at hb
    exact (Nat.one_lt_pow (by omega) (by decide)).not_ge hb
  exact GridWindow.of_simple hh ((shortcut_first_hit_inj he hf).mono (Set.Iio_subset_Iio hk))

end FormalDerivativeCollatz.Coupling
