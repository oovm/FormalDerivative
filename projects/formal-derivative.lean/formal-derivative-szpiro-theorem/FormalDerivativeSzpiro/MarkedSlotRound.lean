import FormalDerivativeSzpiro.MarkedSlotLoss

/-! Choose integer caps before the reduction. The strict gap absorbs
the endpoint of the jet and the rounding of the degree independently. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Filter

theorem slot_round_budget {n : ℕ} (hn : 2 ≤ n) {C ρ l : ℝ} (hc : 0 ≤ C)
    (hgap : 2*C < n*(ρ-l)) :
    ∀ᶠ T : ℕ in atTop, ∃ d m : ℕ, 2*d ≤ n*m ∧
      (C*T < (d:ℝ)+1) ∧ ∀ (q R L : ℕ), 0 < q → ρ*T*q ≤ (R:ℝ)+1 →
        R+1 < L + (m+1)*q → l*T*q < L := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < n*(ρ-l)-2*C := sub_pos.mpr hgap
  obtain ⟨t,ht⟩ := exists_nat_gt (2*n/(n*(ρ-l)-2*C))
  filter_upwards [eventually_ge_atTop t] with T hT
  have ht' := (div_lt_iff₀ hpos).mp (ht.trans_le (Nat.cast_le.mpr hT))
  let d := ⌊C*T⌋₊
  let m := ⌈2*C*T/n⌉₊
  have hd : (d:ℝ) ≤ C*T := Nat.floor_le (by positivity)
  have hm : 2*C*T ≤ (m:ℝ)*n := (div_le_iff₀ hn').mp (Nat.le_ceil _)
  have hm' : (m:ℝ) < 2*C*T/n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbound : (m:ℝ)+1 < (ρ-l)*T := by
    have he := (lt_div_iff₀ hn').mp (show (m:ℝ)-1 < 2*C*T/n by linarith only [hm'])
    apply lt_of_mul_lt_mul_left _ hn'.le
    linarith only [ht',he]
  refine ⟨d,m,?_,Nat.lt_floor_add_one _,?_⟩
  · have he : 2*(d:ℝ) ≤ n*(m:ℝ) := by linarith only [hd,hm]
    exact_mod_cast he
  intro q R L hq hR hL
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have he : (R:ℝ)+1 < (L:ℝ)+((m:ℝ)+1)*q := by exact_mod_cast hL
  linarith only [hR,he,mul_lt_mul_of_pos_right hbound hq']

end FormalDerivative.Szpiro.FieldProfile.Line
