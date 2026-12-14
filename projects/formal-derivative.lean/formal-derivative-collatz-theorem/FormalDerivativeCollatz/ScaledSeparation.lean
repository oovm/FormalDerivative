import FormalDerivativeCollatz.RightGap
import FormalDerivativeCollatz.CrossDistance

/-! Distinct bounded endpoints have uniformly separated scaled
preimages on every ray bounded away from zero. -/

namespace FormalDerivativeCollatz

open Function
set_option autoImplicit false
set_option maxHeartbeats 1000000

def scaledPreimages (y : ℕ) : Set ℝ :=
  {x | ∃ j n : ℕ, x = (n:ℝ)/2^j ∧ shortcut^[j] n = y}

private theorem dist_scaled (n m j : ℕ) :
    (Nat.dist n m : ℝ) = 2^j * dist ((n:ℝ)/2^j) ((m:ℝ)/2^j) := by
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^j),
    mul_div_cancel₀ _ (by positivity)]
  rcases le_total n m with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

private theorem common_depth {x : ℝ} {y : ℕ} (h : x ∈ scaledPreimages y) (d : ℕ) :
    ∃ j n : ℕ, j ≥ d ∧ x = (n:ℝ)/2^j ∧ shortcut^[j] n = y := by
  obtain ⟨j,n,rfl,he⟩ := h
  refine ⟨j+d,2^d*n,by omega,?_,by rw [iterate_add_apply,shortcut_even_run,he]⟩
  push_cast
  rw [pow_add]
  field_simp

private theorem scaled_odd_bound {a : ℝ} {r B j n : ℕ} (ha : 0 < a)
    (hr : (B:ℝ) < 3^r*a) (hn : a ≤ (n:ℝ)/2^j) (hb : shortcut^[j] n ≤ B) :
    oddSteps j n ≤ r := by
  by_contra! h
  have hs := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h.le
  exact hr.not_ge (((mul_le_mul hs hn ha.le (by positivity)).trans
    (orbit_lower_real j n)).trans (by exact_mod_cast hb))

theorem scaled_preimage_separation {a x z : ℝ} {y v B r : ℕ}
    (ha : 0 < a) (hr : (B:ℝ) < 3^r*a) (hy : y ≤ B) (hv : v ≤ B)
    (hx : x ∈ scaledPreimages y) (hz : z ∈ scaledPreimages v)
    (hl : a ≤ x) (hu : a ≤ z) (hne : y ≠ v) :
    1 / (3:ℝ)^(2*r*(2*r+1)) ≤ dist x z := by
  obtain ⟨i,m,hm,he⟩ := hz
  obtain ⟨j,n,hij,hx',hn⟩ := common_depth hx i
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  let w := 2^k*m
  have hw : shortcut^[i+k] w = v := by
    unfold w
    rw [iterate_add_apply,shortcut_even_run,he]
  have hz' : z = (w:ℝ)/2^(i+k) := by
    unfold w
    rw [hm,pow_add]
    push_cast
    field_simp
  rw [hx'] at hl ⊢
  rw [hz'] at hu ⊢
  have h₁ := scaled_odd_bound ha hr hl (hn.le.trans hy)
  have h₂ := scaled_odd_bound ha hr hu (hw.le.trans hv)
  let R := oddSteps (i+k) n + oddSteps (i+k) w
  have hR : R ≤ 2*r := by unfold R; omega
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.mul_le_mul hR (Nat.succ_le_succ hR))
  have ht : 2^(i+k) ≤ 3^(2*r*(2*r+1))*Nat.dist n w :=
    (distinct_endpoints_cost (j := i+k) (n := n) (m := w) (by rwa [hn,hw])).trans
      (Nat.mul_le_mul_right _ hpow)
  have hh : (2:ℝ)^(i+k) ≤ 3^(2*r*(2*r+1))*(Nat.dist n w:ℝ) := by exact_mod_cast ht
  rw [dist_scaled n w (i+k),mul_left_comm] at hh
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(i+k))
  rwa [mul_one]

theorem scaled_closure_unique {x : ℝ} {y v : ℕ} (hx : 0 < x)
    (hy : x ∈ closure (scaledPreimages y)) (hv : x ∈ closure (scaledPreimages v)) :
    y = v := by
  by_contra hne
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ((↑(max y v):ℝ)/(x/2)) (by norm_num : (1:ℝ) < 3)
  rw [div_lt_iff₀ (by positivity)] at hr
  let δ := 1 / (3:ℝ)^(2*r*(2*r+1))
  have hd : 0 < min (x/2) (δ/2) := by unfold δ; positivity
  obtain ⟨a,ha,ha'⟩ := Metric.mem_closure_iff.mp hy _ hd
  obtain ⟨b,hb,hb'⟩ := Metric.mem_closure_iff.mp hv _ hd
  have h₁ := lt_min_iff.mp ha'
  have h₂ := lt_min_iff.mp hb'
  have hl : x/2 ≤ a := by linarith [(le_abs_self (x-a)).trans (Real.dist_eq x a).ge]
  have hu : x/2 ≤ b := by linarith [(le_abs_self (x-b)).trans (Real.dist_eq x b).ge]
  have hsep : δ ≤ dist a b := scaled_preimage_separation (by positivity) hr
    (le_max_left _ _) (le_max_right _ _) ha hb hl hu hne
  have ht := dist_triangle a x b
  rw [dist_comm a x] at ht
  linarith

end FormalDerivativeCollatz
