import FormalDerivativeCollatz.RealRaySpectrum

/-! In every open positive interval there is a ray with a pure power
of three in the denominator whose recurring endpoints halve to the
prescribed unit target. The denominator can be required to be large. -/

namespace FormalDerivativeCollatz

open Real Function
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem triadic_multiple_in_interval {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {y : ℕ} (hy : 0 < y) (R : ℕ) :
    ∃ r L : ℕ, R ≤ r ∧ a < (↑(2^L*y:ℕ):ℝ)/↑(3^(r+1):ℕ) ∧
      (↑(2^L*y:ℕ):ℝ)/↑(3^(r+1):ℕ) < b := by
  have hb := ha.trans hab
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((y:ℝ)/a) (by norm_num : (1:ℝ) < 3)
  let s := k+R+1
  have hs : (y:ℝ) < 3^s*a :=
    (div_lt_iff₀ ha).mp (hk.trans_le (pow_le_pow_right₀ (by norm_num) (by unfold s; omega)))
  have hl := log_lt_log (by positivity : 0 < (y:ℝ)) hs
  rw [log_mul (by positivity) ha.ne',log_pow] at hl
  obtain ⟨q,i,j,h₁,h₂⟩ := dyadic_ternary_log_bracket
    (show log a + s*log 3 - log y < log b + s*log 3 - log y by
      linarith [log_lt_log ha hab])
  have hij : i < j := by
    by_contra! h
    have ht := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ i by exact_mod_cast h)
      (log_pos (by norm_num : (1:ℝ) < 2)).le
    have hq : 0 ≤ (q:ℝ)*log 3 := mul_nonneg (by positivity) (log_pos (by norm_num)).le
    linarith
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  rw [Nat.cast_add i L,add_mul (i:ℝ) L] at h₁ h₂
  refine ⟨q+(k+R),L,by omega,?_⟩
  push_cast
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  rw [show q+(k+R)+1 = q+s by unfold s; omega]
  have hm : log ((2:ℝ)^L*y) = L*log 2 + log y := by
    rw [log_mul (by positivity) (by positivity),log_pow]
  have he (z : ℝ) (hz : 0 < z) : log (z * 3^(q+s)) = log z + (q+s:ℝ)*log 3 := by
    rw [log_mul hz.ne' (by positivity),log_pow,Nat.cast_add]
  constructor <;> rw [← log_lt_log_iff (by positivity) (by positivity),hm]
  · rw [he a ha]
    linarith
  · rw [he b hb]
    linarith

theorem prescribed_returns_in_interval {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {y : ℕ} (hy : y%3 ≠ 0) (R : ℕ) :
    ∃ r L A : ℕ, R ≤ r ∧
      let x := (↑(2^L*y:ℕ):ℝ)/↑(3^(r+1):ℕ)
      x ∈ Set.Ioo a b ∧ ∀ l : ℕ, ∀ i ≤ 1,
        let j := A+2*3^r*l+i
        prefixEndpoint x j = 2^L*y ∧
          ordinary^[L+(j+(r+1))] (dyadicPrefix x j) = y := by
  obtain ⟨r,L,hr,hl,hu⟩ := triadic_multiple_in_interval ha hab (show 0 < y by omega) R
  have hz : (2^L*y)%3 ≠ 0 := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h) with h|h
    · have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact hy (Nat.mod_eq_zero_of_dvd h)
  obtain ⟨H,_,h⟩ := triadic_consecutive_returns hz r
  refine ⟨r,L,H+r,hr,⟨hl,hu⟩,fun l i hi => ?_⟩
  dsimp only
  rw [add_right_comm H r]
  obtain ⟨he,hc⟩ := h l i hi
  refine ⟨he,?_⟩
  have ht := (shortcut_ordinary_counts (dyadicPrefix ((↑(2^L*y:ℕ):ℝ)/↑(3^(r+1):ℕ))
    (H+2*3^r*l+r+i)) (H+2*3^r*l+r+i)).1
  rw [hc,he] at ht
  rw [iterate_add_apply,ht,ordinary_even_run]

theorem counterexample_periodic_pairs (hf : ¬ IntegerCollatz)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (R : ℕ) :
    ∃ r z A : ℕ, R ≤ r ∧ z%3 ≠ 0 ∧
      let x := (z:ℝ)/↑(3^(r+1):ℕ)
      x ∈ Set.Ioo a b ∧ ∀ l : ℕ, ∀ i ≤ 1,
        MissesOne (dyadicPrefix x (A+2*3^r*l+i)) := by
  change ¬ ∀ n : ℕ, 0 < n → HitsOne n at hf
  push Not at hf
  obtain ⟨n,hn,hm⟩ := hf
  obtain ⟨k,hk⟩ := orbit_unit_target hn
  obtain ⟨r,L,A,hr,hl,h⟩ := prescribed_returns_in_interval ha hab hk R
  refine ⟨r,2^L*ordinary^[k] n,A,hr,?_,hl,fun l i hi hh => ?_⟩
  · intro h₁
    rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h₁) with h₁|h₁
    · have := Nat.prime_three.dvd_of_dvd_pow h₁
      omega
    · exact hk (Nat.mod_eq_zero_of_dvd h₁)
  · apply hm
    apply (hitsOne_iff_iterate n k).mpr
    rw [← (h l i hi).2]
    exact (hitsOne_iff_iterate _ _).mp hh

theorem integerCollatz_iff_triadic_pair_windows :
    IntegerCollatz ↔ ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∃ R : ℕ, ∀ r ≥ R, ∀ z : ℕ, z%3 ≠ 0 →
      let x := (z:ℝ)/↑(3^(r+1):ℕ)
      x ∈ Set.Ioo a b → ∀ M : ℕ, ∃ N ≥ M, ∀ j : ℕ, N ≤ j → j < N+2*3^r →
        ∃ i ≤ 1, HitsOne (dyadicPrefix x (j+i)) := by
  constructor
  · intro h
    refine ⟨1,2,by norm_num,by norm_num,0,fun r _ z _ => ?_⟩
    intro x hx M
    refine ⟨M,le_rfl,fun j _ _ => ⟨0,by decide,h _ ?_⟩⟩
    apply Nat.le_floor
    push_cast
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hx.1.le
  · rintro ⟨a,b,ha,hab,R,h⟩
    by_contra hf
    obtain ⟨r,z,A,hr,hz,hx,hm⟩ := counterexample_periodic_pairs hf ha hab R
    obtain ⟨N,hN,hj⟩ := h r hr z hz hx A
    let p := 2*3^r
    let l := (N-A+p-1)/p
    have hp : 0 < p := by unfold p; positivity
    have hq : p*l ≤ N-A+p-1 := Nat.mul_div_le _ _
    have hw : N-A+p-1 < p*l+p := by
      have := Nat.mod_add_div (N-A+p-1) p
      have := Nat.mod_lt (N-A+p-1) hp
      unfold l
      omega
    obtain ⟨i,hi,hh⟩ := hj (A+p*l) (by omega) (by change A+p*l < N+p; omega)
    exact hm l i hi hh

end FormalDerivativeCollatz
