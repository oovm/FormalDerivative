import FormalDerivativeCollatz.RationalSpectrum
import FormalDerivativeCollatz.SurvivingPair
import FormalDerivativeCollatz.ShortcutEnvelope

/-! On a fixed real ray, bounded odd counts at arbitrarily late levels
force a rational coordinate with denominator supported on two and three. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 850000

def SparsePrefixes (x : ℝ) (r : ℕ) : Prop :=
  ∀ N : ℕ, ∃ j ≥ N, oddSteps j (dyadicPrefix x j) ≤ r

def SixDenominator (x : ℝ) : Prop :=
  ∃ k r y : ℕ, 3^r * (2^k*x) = y

theorem prefix_orbit_estimate {x : ℝ} (hx : 0 < x) (k l : ℕ) :
    let n := dyadicPrefix x (k+l)
    let s := oddSteps k n
    |3^s * (2^l*x) - (shortcut^[k] n : ℝ)| ≤ 3^s := by
  let n := dyadicPrefix x (k+l)
  let s := oddSteps k n
  have hf : (n:ℝ) ≤ 2^k*(2^l*x) ∧ 2^k*(2^l*x) < (n:ℝ)+1 := by
    rw [← mul_assoc,← pow_add]
    exact (Nat.floor_eq_iff (by positivity : 0 ≤ (2:ℝ)^(k+l)*x)).mp rfl
  have hu : (2:ℝ)^k * shortcut^[k] n < 3^s * ((n:ℝ)+2^k) := by
    exact_mod_cast shortcut_affine_upper k n
  have hb : (3:ℝ)^s*n ≤ 2^k * (shortcut^[k] n:ℝ) := by
    exact_mod_cast (show 3^s*n ≤ 2^k * shortcut^[k] n from
      (Nat.le_add_right _ (fineOffset k n)).trans_eq (fine_affine k n).symm)
  have hp := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
  have hl := mul_le_mul_of_nonneg_left hf.1 (by positivity : (0:ℝ) ≤ 3^s)
  have hr := mul_le_mul_of_nonneg_left (hf.2.le.trans (add_le_add_right hp _))
    (by positivity : (0:ℝ) ≤ 3^s)
  change |3^s * (2^l*x) - (shortcut^[k] n : ℝ)| ≤ 3^s
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^k) <;>
    linarith only [hu,hb,hl,hr]

private theorem zero_odd_steps {l n : ℕ} (h : oddSteps l n = 0) :
    n = 2^l*shortcut^[l] n := by
  induction l generalizing n with
  | zero => simp
  | succ l ih =>
    rw [oddSteps_head] at h
    have ht := twice_shortcut n
    rw [show n%2 = 0 by omega,pow_zero,one_mul,add_zero] at ht
    rw [iterate_succ_apply,pow_succ',mul_assoc,← ih (by omega),ht]

private theorem gap_from_naturals {u : ℝ} (hu : 0 < u) (h : ∀ m : ℕ, u ≠ m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, ε ≤ |u-(m:ℝ)| := by
  have hm := Nat.floor_le hu.le
  have hp := Nat.lt_floor_add_one u
  have hs : (⌊u⌋₊:ℝ) < u := lt_of_le_of_ne hm (h _).symm
  refine ⟨min (u-⌊u⌋₊) (⌊u⌋₊+1-u),lt_min (by linarith) (by linarith),fun m => ?_⟩
  rcases le_or_gt m ⌊u⌋₊ with h₁|h₁
  · have hc : (m:ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h₁
    exact (min_le_left _ _).trans ((sub_le_sub_left hc _).trans (le_abs_self _))
  · have hc : (⌊u⌋₊:ℝ)+1 ≤ m := by exact_mod_cast h₁
    exact (min_le_right _ _).trans (by linarith [neg_le_abs (u-(m:ℝ))])

private theorem forced_odd_tail {x : ℝ} (hx : 0 < x) (r : ℕ)
    (h : ∀ m : ℕ, 3^r*x ≠ (m:ℝ)) :
    ∃ l : ℕ, ∀ k : ℕ, oddSteps (k+l) (dyadicPrefix x (k+l)) ≤ r →
      oddSteps k (dyadicPrefix x (k+l)) < r := by
  obtain ⟨ε,hε,hgap⟩ := gap_from_naturals (by positivity : 0 < (3:ℝ)^r*x) h
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt ((3:ℝ)^r/ε) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hε] at hl
  refine ⟨l,fun k hk => ?_⟩
  let n := dyadicPrefix x (k+l)
  rw [oddSteps_concat] at hk
  by_contra! hh
  have he : oddSteps k n = r := by unfold n; omega
  have hz : oddSteps l (shortcut^[k] n) = 0 := by unfold n; omega
  have ht := prefix_orbit_estimate hx k l
  change |3^oddSteps k n * (2^l*x) - (shortcut^[k] n:ℝ)| ≤ 3^oddSteps k n at ht
  have hm := congrArg (Nat.cast : ℕ → ℝ) (zero_odd_steps hz)
  push_cast at hm
  rw [he,hm,mul_left_comm ((3:ℝ)^r),← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^l)] at ht
  exact hl.not_ge ((mul_le_mul_of_nonneg_left (hgap _) (by positivity)).trans ht)

theorem SparsePrefixes.six_denominator {x : ℝ} {r : ℕ} (h : SparsePrefixes x r)
    (hx : 0 < x) : SixDenominator x := by
  induction r generalizing x with
  | zero =>
    by_cases ht : ∃ m : ℕ, (3:ℝ)^0*x = m
    · obtain ⟨m,hm⟩ := ht
      exact ⟨0,0,m,by simpa using hm⟩
    push Not at ht
    obtain ⟨l,hl⟩ := forced_odd_tail hx 0 ht
    obtain ⟨j,hj,hj'⟩ := h l
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hj
    rw [hk,add_comm l] at hj'
    exact (Nat.not_lt_zero _ (hl k hj')).elim
  | succ r ih =>
    by_cases ht : ∃ m : ℕ, (3:ℝ)^(r+1)*x = m
    · obtain ⟨m,hm⟩ := ht
      exact ⟨0,r+1,m,by simpa using hm⟩
    push Not at ht
    obtain ⟨l,hl⟩ := forced_odd_tail hx (r+1) ht
    have hs : SparsePrefixes (2^l*x) r := by
      intro N
      obtain ⟨j,hj,hj'⟩ := h (N+l)
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show l ≤ j by omega)
      rw [hk,add_comm l] at hj'
      refine ⟨k,by omega,?_⟩
      rw [prefix_mul_pow]
      exact Nat.le_of_lt_succ (hl k hj')
    obtain ⟨a,b,m,hm⟩ := ih hs (by positivity)
    exact ⟨a+l,b,m,by rw [pow_add,mul_assoc,hm]⟩

end FormalDerivativeCollatz
