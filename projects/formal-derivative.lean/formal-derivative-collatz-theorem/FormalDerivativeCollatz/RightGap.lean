import FormalDerivativeCollatz.RealRaySpectrum

/-! A right neighborhood free of low endpoints. The neighborhood
and depth depend only on the real coordinate and the endpoint bound,
not on the approximating dyadic point. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem orbit_upper_real (j n : ℕ) :
    (shortcut^[j] n : ℝ) < 3^oddSteps j n * ((n:ℝ)/2^j+1) := by
  have hu : (2:ℝ)^j*shortcut^[j] n < 3^oddSteps j n*((n:ℝ)+2^j) := by
    exact_mod_cast shortcut_affine_upper j n
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^j)
  convert hu using 1
  field_simp

private theorem orbit_lower_real (j n : ℕ) :
    (3:ℝ)^oddSteps j n * ((n:ℝ)/2^j) ≤ shortcut^[j] n := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (shortcut^[j] n:ℝ)]
  exact_mod_cast (show 3^oddSteps j n*n ≤ 2^j*shortcut^[j] n by rw [fine_affine]; omega)

private theorem gap_above (x : ℝ) (hx : 0 < x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m : ℕ, x < m → x+ε ≤ m := by
  refine ⟨⌊x⌋₊+1-x,by linarith [Nat.lt_floor_add_one x],fun m hm => ?_⟩
  have hlt : (⌊x⌋₊:ℝ) < m := (Nat.floor_le hx.le).trans_lt hm
  have h₁ : (⌊x⌋₊:ℝ)+1 ≤ m := by exact_mod_cast (show ⌊x⌋₊ < m by exact_mod_cast hlt)
  linarith

private theorem odd_in_last_block {x : ℝ} (hx : 0 < x) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ l : ℕ, ∀ k n : ℕ,
      x < (n:ℝ)/2^(k+l) → (n:ℝ)/2^(k+l) < x+δ →
      oddSteps (k+l) n ≤ r → oddSteps k n < r := by
  obtain ⟨ε,hε,hgap⟩ := gap_above (3^r*x) (by positivity)
  let δ := ε/(2*3^r)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ) < 2)
  have hdl : 1/(2:ℝ)^l < δ := by
    rw [div_lt_iff₀ hd,mul_comm] at hl
    exact (div_lt_iff₀ (by positivity)).mpr hl
  refine ⟨δ,hd,l,fun k n hn hu hc => ?_⟩
  rw [oddSteps_concat] at hc
  by_contra! h
  have he : oddSteps k n = r := by omega
  have hz : oddSteps l (shortcut^[k] n) = 0 := by omega
  have hp : shortcut^[k] n = 2^l * shortcut^[k+l] n := by
    rw [add_comm k,iterate_add_apply]
    exact zero_odd_steps hz
  have hlo := orbit_lower_real k n
  have hup := orbit_upper_real k n
  rw [he,hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hlo hup
  have ht : (n:ℝ)/2^k = 2^l*((n:ℝ)/2^(k+l)) := by rw [pow_add]; field_simp
  rw [ht,mul_left_comm] at hlo
  have hlt := lt_of_lt_of_le (mul_lt_mul_of_pos_left hn
    (by positivity : (0:ℝ) < 3^r)) (le_of_mul_le_mul_left hlo (by positivity))
  have hg := hgap _ hlt
  have hs : (shortcut^[k+l] n:ℝ) < 3^r*((n:ℝ)/2^(k+l)+1/2^l) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^l)
    rw [ht] at hup
    convert hup using 1
    field_simp
  have hh := mul_lt_mul_of_pos_left (add_lt_add hu hdl) (by positivity : (0:ℝ) < 3^r)
  have eq : (3:ℝ)^r*(x+δ+δ) = 3^r*x+ε := by unfold δ; field_simp; ring
  exact hg.not_gt (hs.trans (hh.trans_eq eq))

theorem right_gap_oddSteps {x : ℝ} (hx : 0 < x) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ n : ℕ,
      x < (n:ℝ)/2^j → (n:ℝ)/2^j < x+δ → r < oddSteps j n := by
  induction r generalizing x with
  | zero =>
    obtain ⟨δ,hd,l,hl⟩ := odd_in_last_block hx 0
    refine ⟨δ,hd,l,fun j hj n hn hu => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm l] at hn hu ⊢
    exact lt_of_not_ge fun h => Nat.not_lt_zero _ (hl k n hn hu h)
  | succ r ih =>
    obtain ⟨δ,hd,l,hl⟩ := odd_in_last_block hx (r+1)
    obtain ⟨η,hη,K,hK⟩ := ih (by positivity : 0 < 2^l*x)
    refine ⟨min δ (η/2^l),lt_min hd (by positivity),K+l,fun j hj n hn hu => ?_⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show l ≤ j by omega)
    rw [hk,add_comm l] at hn hu ⊢
    by_contra! hc
    have ht := hl k n hn (hu.trans_le (add_le_add_right (min_le_left _ _) _)) hc
    have hb := hu.trans_le (add_le_add_right (min_le_right _ _) _)
    have he : (n:ℝ)/2^k = 2^l*((n:ℝ)/2^(k+l)) := by rw [pow_add]; field_simp
    have h₁ : 2^l*x < (n:ℝ)/2^k := by rw [he]; exact mul_lt_mul_of_pos_left hn (by positivity)
    have h₂ : (n:ℝ)/2^k < 2^l*x+η := by
      rw [he]
      have := mul_lt_mul_of_pos_left hb (by positivity : (0:ℝ) < 2^l)
      rwa [mul_add,mul_div_cancel₀ _ (by positivity)] at this
    have := hK k (by omega) n h₁ h₂
    omega

theorem right_gap_endpoint {x : ℝ} (hx : 0 < x) (B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ n : ℕ,
      x < (n:ℝ)/2^j → (n:ℝ)/2^j < x+δ → B < shortcut^[j] n := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((B:ℝ)/x) (by norm_num : (1:ℝ) < 3)
  rw [div_lt_iff₀ hx] at hr
  obtain ⟨δ,hd,J,h⟩ := right_gap_oddSteps hx r
  refine ⟨δ,hd,J,fun j hj n hn hu => ?_⟩
  have hs := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (h j hj n hn hu).le
  have hw := hr.trans_le ((mul_le_mul hs hn.le hx.le (by positivity)).trans (orbit_lower_real j n))
  exact_mod_cast hw

theorem strict_upper_prefix_tendsto {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun j : ℕ => shortcut^[j] (dyadicPrefix x j + 1))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop.2 fun B => ?_
  obtain ⟨δ,hd,J,h⟩ := right_gap_endpoint hx B
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/δ) (by norm_num : (1:ℝ) < 2)
  refine Filter.eventually_atTop.2 ⟨max J K,fun j hj => ?_⟩
  have ht := hK.trans_le (pow_le_pow_right₀ (by norm_num) (by omega : K ≤ j))
  rw [div_lt_iff₀ hd] at ht
  refine le_of_lt (h j (by omega) _ ?_ ?_)
  · rw [lt_div_iff₀ (by positivity),mul_comm]
    push_cast
    exact Nat.lt_floor_add_one _
  · rw [div_lt_iff₀ (by positivity),add_mul,mul_comm x,mul_comm δ]
    push_cast
    exact add_lt_add_of_le_of_lt (Nat.floor_le (by positivity)) ht

theorem scaled_low_endpoint_gap {x : ℝ} (hx : 0 < x) (B : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j n : ℕ,
      x < (n:ℝ)/2^j → (n:ℝ)/2^j < x+δ → B < shortcut^[j] n := by
  obtain ⟨δ,hd,J,h⟩ := right_gap_endpoint hx B
  obtain ⟨ε,he,hg⟩ := gap_above (2^J*x) (by positivity)
  refine ⟨min δ (ε/2^J),lt_min hd (by positivity),fun j n hn hu => ?_⟩
  rcases le_total J j with hj|hj
  · exact h j hj n hn (hu.trans_le (add_le_add_right (min_le_left _ _) _))
  have hb := hu.trans_le (add_le_add_right (min_le_right _ _) _)
  have hlo := mul_lt_mul_of_pos_left hn (by positivity : (0:ℝ) < 2^J)
  have hhi := mul_lt_mul_of_pos_left hb (by positivity : (0:ℝ) < 2^J)
  have ht : 2^J*((n:ℝ)/2^j) = (↑(2^(J-j)*n:ℕ):ℝ) := by
    push_cast
    nth_rw 1 [← Nat.sub_add_cancel hj]
    rw [pow_add]
    field_simp
  rw [ht] at hlo hhi
  rw [mul_add,mul_div_cancel₀ _ (by positivity)] at hhi
  exact (hhi.not_ge (hg _ hlo)).elim

end FormalDerivativeCollatz
