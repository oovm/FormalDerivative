import FormalDerivativeCollatz.SparsePrefixes

/-! Exact classification on the positive real half-line. A bounded
subsequence of endpoints can always be replaced by a constant one
whose indices form an infinite arithmetic progression. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

noncomputable def prefixEndpoint (x : ℝ) (j : ℕ) : ℕ := shortcut^[j] (dyadicPrefix x j)

def BoundedReturns (x : ℝ) : Prop :=
  ∃ B : ℕ, ∀ N : ℕ, ∃ j ≥ N, prefixEndpoint x j ≤ B

def ProgressionReturns (x : ℝ) : Prop :=
  ∃ a p z : ℕ, 0 < p ∧ ∀ l : ℕ, prefixEndpoint x (a+p*l) = z

theorem BoundedReturns.sparse {x : ℝ} (h : BoundedReturns x) (hx : 0 < x) :
    ∃ r : ℕ, SparsePrefixes x r := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (2/x) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hx] at hK
  obtain ⟨R,hR⟩ := pow_unbounded_of_one_lt ((2:ℝ)*B/x) (by norm_num : (1:ℝ) < 3)
  rw [div_lt_iff₀ hx] at hR
  refine ⟨R,fun N => ?_⟩
  obtain ⟨j,hj,hb⟩ := hB (max N K)
  refine ⟨j,by omega,?_⟩
  let n := dyadicPrefix x j
  have ht : 2 < (2:ℝ)^j*x := hK.trans_le (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (by omega : K ≤ j)) hx.le)
  have hf : 2^j*x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (3:ℝ)^oddSteps j n * n ≤ (2:ℝ)^j*B := by
    exact_mod_cast (show 3^oddSteps j n*n ≤ 2^j*B from
      le_trans ((Nat.le_add_right _ (fineOffset j n)).trans_eq (fine_affine j n).symm)
        (Nat.mul_le_mul_left _ hb))
  by_contra! hr
  have hs : (3:ℝ)^R ≤ 3^oddSteps j n := pow_le_pow_right₀ (by norm_num) hr.le
  have ha := mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ) by positivity)
  have hm := mul_lt_mul_of_pos_left (by linarith : (2:ℝ)^j*x < 2*n)
    (by positivity : (0:ℝ) < 3^R)
  have hw := mul_lt_mul_of_pos_left hR (by positivity : (0:ℝ) < 2^j)
  linarith only [ha,hm,hw,hu]

private theorem progression_of_triadic {x : ℝ} {r y : ℕ} (h : (3:ℝ)^r*x = y) :
    ProgressionReturns x := by
  induction r generalizing y with
  | zero =>
    simp only [pow_zero,one_mul] at h
    refine ⟨0,1,y,by decide,fun l => ?_⟩
    rw [prefixEndpoint,h,dyadicPrefix,← Nat.cast_ofNat (R := ℝ) (n := 2),
      ← Nat.cast_pow,← Nat.cast_mul,Nat.floor_natCast,shortcut_even_run]
  | succ r ih =>
    by_cases hu : y%3 = 0
    · obtain ⟨v,rfl⟩ := Nat.dvd_of_mod_eq_zero hu
      apply ih (y := v)
      rw [pow_succ',mul_assoc,Nat.cast_mul,Nat.cast_ofNat] at h
      linarith
    obtain ⟨H,_,hH⟩ := triadic_consecutive_returns hu r
    have hx : x = (y:ℝ)/↑(3^(r+1):ℕ) := by
      rw [eq_div_iff (by positivity)]
      push_cast
      rwa [mul_comm]
    refine ⟨H+r,2*3^r,y,by positivity,fun l => ?_⟩
    rw [prefixEndpoint,hx,add_right_comm]
    exact (hH l 0 (by decide)).1

theorem SixDenominator.progression {x : ℝ} (h : SixDenominator x) :
    ProgressionReturns x := by
  obtain ⟨k,r,y,he⟩ := h
  obtain ⟨a,p,z,hp,hz⟩ := progression_of_triadic he
  refine ⟨a+k,p,shortcut^[k] z,hp,fun l => ?_⟩
  have hh := hz l
  rw [prefixEndpoint,prefix_mul_pow] at hh
  rw [prefixEndpoint,add_right_comm,← hh,← iterate_add_apply,add_comm k]

theorem ProgressionReturns.bounded {x : ℝ} (h : ProgressionReturns x) :
    BoundedReturns x := by
  obtain ⟨a,p,z,hp,hz⟩ := h
  exact ⟨z,fun N => ⟨a+p*N,(Nat.le_mul_of_pos_left N hp).trans
    (Nat.le_add_left _ _),(hz N).le⟩⟩

theorem bounded_returns_iff_six_denominator {x : ℝ} (hx : 0 < x) :
    BoundedReturns x ↔ SixDenominator x := by
  refine ⟨fun h => ?_,fun h => h.progression.bounded⟩
  obtain ⟨r,hr⟩ := h.sparse hx
  exact hr.six_denominator hx

theorem prefix_endpoint_tendsto_of_not_six {x : ℝ} (hx : 0 < x) (h : ¬ SixDenominator x) :
    Filter.Tendsto (prefixEndpoint x) Filter.atTop Filter.atTop := by
  have hb := mt (bounded_returns_iff_six_denominator hx).mp h
  unfold BoundedReturns at hb
  push Not at hb
  exact Filter.tendsto_atTop.2 fun B => Filter.eventually_atTop.2
    (by obtain ⟨N,hN⟩ := hb B; exact ⟨N,fun j hj => (hN j hj).le⟩)

end FormalDerivativeCollatz
