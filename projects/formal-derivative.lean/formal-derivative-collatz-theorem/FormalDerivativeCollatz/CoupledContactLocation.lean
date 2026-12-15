import FormalDerivativeCollatz.CoupledContactSpacing

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Real

theorem BranchPoint.interval {A h q u X k : ℕ}
    (hu : BranchPoint A h q u) (hx : 0 < X) (hk : 12 ≤ k) (hh : k ≤ 2^h-1)
    (hl : log X+1/k < ((A+7*q+h:ℕ):ℝ)*log 2-q*log 3)
    (hr : ((A+7*q+h:ℕ):ℝ)*log 2-q*log 3 < log X+6/k) :
    X < u ∧ u+1 ≤ 2*X ∧ k*(u+1) ≤ (k+12)*X := by
  have hp : 0 < 2^h-1 := by omega
  have ht := hu.location
  have ha : 0 < u := by
    by_contra! hf
    have hw : 0 < 2^(A+7*q)*(2^h-1) := by positivity
    have h₁ := ht.1
    rw [show u = 0 by omega,mul_zero] at h₁
    omega
  have h₁ := log_le_log (by positivity : (0:ℝ) < 2^(A+7*q)*((2^h-1:ℕ):ℝ))
    (by exact_mod_cast ht.1 : (2:ℝ)^(A+7*q)*((2^h-1:ℕ):ℝ) ≤ 3^q*u)
  have h₂ := log_le_log (by positivity : (0:ℝ) < 3^q*((u+1:ℕ):ℝ))
    (by exact_mod_cast ht.2 : (3:ℝ)^q*((u+1:ℕ):ℝ) ≤ 2^(A+7*q)*2^h)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at h₁
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow] at h₂
  have h₃ := (log_width hp (Nat.le_succ _)).2
  rw [show (2^h-1:ℕ).succ = 2^h by omega,Nat.cast_pow,Nat.cast_ofNat,log_pow] at h₃
  have h₄ : (2:ℝ)^h-((2^h-1:ℕ):ℝ) = 1 := by
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^h by omega)]
    push_cast
    ring
  rw [h₄] at h₃
  have h₅ := h₃.trans (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hh))
  rw [Nat.cast_add] at hl hr
  have hxu : X < u := by
    have he : log X < log u := by linarith only [hl,h₁,h₅]
    exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp he
  refine ⟨hxu,target_integer_interval hx hk (by omega) ?_⟩
  rw [← log_lt_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp]
  linarith only [hr,h₂]

theorem contact_mesh {X k r : ℕ} (hx : 0 < X) (hm : RotationDenominator k)
    (hk : 12 ≤ k) (hr : k ≤ r) (hs : 18*r ≤ Nat.log 2 X) :
    ∃ A q, r ≤ q ∧ q < 2*r ∧ Nat.log 2 X < A+18*r ∧
      ∀ u, BranchPoint A (4*r) q u →
        X < u ∧ u+1 ≤ 2*X ∧ k*(u+1) ≤ (k+12)*X := by
  have hp : 0 < (k:ℝ) := by positivity
  have h₁ : 0 ≤ log X := log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ X)
  obtain ⟨q,a,ha,hb,hl,hu⟩ := target_mesh hm r (show 0 ≤ log X+1/k by positivity)
  have hz : log X < a*log 2 := by
    have ht : 0 ≤ (q:ℝ)*log 3 := mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num)).le
    linarith only [hl,ht,show 0 < (1:ℝ)/k by positivity]
  have hn : Nat.log 2 X < a := by
    have hc : log X < log ((2:ℝ)^a) := by rwa [log_pow]
    have he := (log_lt_log_iff (by positivity) (by positivity)).mp hc
    exact Nat.log_lt_of_lt_pow hx.ne' (by exact_mod_cast he)
  let A := a-(7*q+4*r)
  have ht : A+7*q+4*r = a := by unfold A; omega
  refine ⟨A,q,ha,by omega,by omega,?_⟩
  intro u hc
  apply hc.interval hx hk
  · have : 4*r < 2^(4*r) := Nat.lt_pow_self (by decide)
    omega
  · rw [ht]
    linarith only [hl]
  · rw [ht,show (6:ℝ)/k = 5/k+1/k by ring]
    linarith only [hu,(target_mesh_width (by omega : 5 ≤ k)).2]

end FormalDerivativeCollatz.Coupling
