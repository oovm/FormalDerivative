import FormalDerivativeCollatz.OrbitGap

/-! Apply the endpoint elimination to two consecutive intervals of actual odd orbits. -/
namespace FormalDerivativeCollatz
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem scaled_first_error {X Y c u E : ℚ} (hu : 0 < u) (hc : 0 ≤ c)
    (hle : c ≤ u) (he : |Y-u*X| ≤ E) : |c/u*Y-c*X| ≤ E := by
  have h : 0 ≤ c/u := div_nonneg hc hu.le
  have h' : c/u ≤ 1 := (div_le_one hu).mpr hle
  rw [show c/u*Y-c*X = c/u*(Y-u*X) by field_simp,abs_mul,abs_of_nonneg h]
  exact (mul_le_of_le_one_left (abs_nonneg _) h').trans he

/-- Only the three endpoint differences remain. The exponents in either
interval may differ by an arbitrary amount between the two orbits. -/
theorem orbit_two_gap_error {x y a b : ℕ → ℕ}
    (hx : ∀ j, 2^a j * x (j+1) = 3*x j+1) (ha : ∀ j, 0 < a j)
    (hy : ∀ j, 2^b j * y (j+1) = 3*y j+1) (hb : ∀ j, 0 < b j)
    (s g w : ℕ) :
    let u := gapInput a s g
    let v := gapInput b s g
    let c := min u v
    let p := gapInput a (s+g) w
    let q := gapInput b (s+g) w
    let z := fun j => gapPoint y j - gapPoint x j
    |(c/v-c/u)*(z (s+g+w)-q*z (s+g))-(q-p)*(c*z s-c/v*z (s+g))| ≤
      4*((1/2 : ℚ)^(g+w) / 3^s) := by
  intro u v c p q z
  have hu : 0 < u := (gapInput_bounds ha s g).1
  have hv : 0 < v := (gapInput_bounds hb s g).1
  have hc : 0 ≤ c := le_min hu.le hv.le
  have hcu : c ≤ u := min_le_left _ _
  have hcv : c ≤ v := min_le_right _ _
  have ht : |c/v-c/u| ≤ 1 := by
    have h₁ := div_nonneg hc hu.le
    have h₂ := div_nonneg hc hv.le
    have h₃ := (div_le_one hu).mpr hcu
    have h₄ := (div_le_one hv).mpr hcv
    rw [abs_le]
    constructor <;> linarith
  have hpq : |q-p| ≤ (1/2 : ℚ)^w := by
    obtain ⟨hp,hp'⟩ := gapInput_bounds ha (s+g) w
    obtain ⟨hq,hq'⟩ := gapInput_bounds hb (s+g) w
    unfold q p
    rw [abs_le]
    constructor <;> linarith
  have hr := recover_gap_endpoint
    (scaled_first_error hu hc hcu (gap_affine_error hx ha s g))
    (scaled_first_error hv hc hcv (gap_affine_error hy hb s g))
  have he := propagate_gap_error ht hpq hr (gap_affine_error hx ha (s+g) w)
    (gap_affine_error hy hb (s+g) w)
  apply he.trans
  have hh : (1/2 : ℚ)^w / 3^(s+g) ≤ (1/2 : ℚ)^(g+w) / 3^s := by
    rw [pow_add (3:ℚ), pow_add (1/2 : ℚ), div_pow, one_pow, div_pow, one_pow]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 2) (by norm_num : (2:ℚ) ≤ 3) g
    field_simp
    nlinarith
  calc
    _ ≤ 2 * ((1/2 : ℚ)^(g+w) / 3^s) +
        (1/2 : ℚ)^w * (2 * ((1/2 : ℚ)^g / 3^s)) :=
      add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) le_rfl
    _ = _ := by rw [pow_add (1/2 : ℚ) g w]; ring

end FormalDerivativeCollatz
