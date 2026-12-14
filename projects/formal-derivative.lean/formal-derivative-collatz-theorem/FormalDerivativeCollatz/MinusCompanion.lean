import FormalDerivativeCollatz.ScaleCarry

/-! A real companion uses the same division exponents as the integer
orbit, with the opposite additive term. Their sum scales exactly. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 900000

structure MinusCompanion (a : ℕ → ℕ) (c : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ c i
  step : ∀ i, (2:ℝ)^a i * c (i+1) + 1 = 3 * c i

variable {a x : ℕ → ℕ} {c : ℕ → ℝ}

theorem MinusCompanion.scale (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (q : ℕ) :
    PureScale a (fun i => q * ((x i : ℝ) + c i)) := by
  intro i
  have hi : (2:ℝ)^a i * x (i+1) = 3 * (x i : ℝ) + 1 := by exact_mod_cast h i
  dsimp
  linear_combination (q : ℝ) * hi + (q : ℝ) * hc.step i

theorem MinusCompanion.normalized (hc : MinusCompanion a c) (r : ℕ) :
    c r / prefixSlope a r = c 0 - (∑ i ∈ range r, (prefixSlope a i)⁻¹) / 3 := by
  induction r with
  | zero => simp [prefixSlope]
  | succ r ih =>
    rw [sum_range_succ,add_div,← sub_sub,← ih,prefixSlope_succ]
    have hp := prefixSlope_pos a r
    field_simp
    linarith [hc.step r]

theorem companion_iff_summable (a : ℕ → ℕ) :
    (∃ c, MinusCompanion a c) ↔ Summable (fun i => (prefixSlope a i)⁻¹) := by
  constructor
  · rintro ⟨c,hc⟩
    refine summable_of_sum_range_le (c := 3 * c 0)
      (fun i => (inv_pos.mpr (prefixSlope_pos _ _)).le) ?_
    intro r
    have hn := div_nonneg (hc.nonneg r) (prefixSlope_pos a r).le
    rw [hc.normalized] at hn
    linarith
  · intro hs
    let f := fun i => (prefixSlope a i)⁻¹
    let u := fun r => (∑' i, f i) - ∑ i ∈ range r, f i
    refine ⟨fun r => prefixSlope a r * u r / 3,⟨?_,?_⟩⟩
    · intro r
      have hu : 0 ≤ u r := sub_nonneg.mpr (hs.sum_le_tsum (range r)
        (fun i _ => (inv_pos.mpr (prefixSlope_pos _ _)).le))
      exact div_nonneg (mul_nonneg (prefixSlope_pos _ _).le hu) (by norm_num)
    · intro r
      have hu : u (r+1) = u r - (prefixSlope a r)⁻¹ := by
        unfold u f
        rw [sum_range_succ]; ring
      rw [hu,prefixSlope_succ]
      have hp := prefixSlope_pos a r
      field_simp
      <;> ring

theorem escape_iff_companion (h : ∀ i, 2^a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) : Injective x ↔ ∃ c, MinusCompanion a c := by
  rw [companion_iff_summable,injective_iff_inverse_slope_summable h ho]

theorem MinusCompanion.block_obstruction (hc : MinusCompanion a c)
    (h : ∀ i, 2^a i * x (i+1) = 3*x i+1) (ho : ∀ i, Odd (x i))
    {q : ℕ} (hq : 0 < q) (u : ℕ → ℕ) {m r : ℕ}
    (hs : q*x m + u m < 2^(∑ t ∈ range r, a (m+t))) :
    ∃ t < r, 1 ≤ roundCost a (fun i => q * c i) u (m+t) := by
  have hx : 0 < x m := by have := Nat.odd_iff.mp (ho m); omega
  obtain ⟨t,ht,hb⟩ := (hc.scale h q).forced_carry (b := fun i => q*x i + u i)
    (m := m) (r := r) (by positivity) hs
  refine ⟨t,ht,?_⟩
  have he (i : ℕ) : (q:ℝ) * (x i + c i) - ((q*x i + u i : ℕ) : ℝ) = q*c i - u i := by
    push_cast
    ring
  simp only [roundCost,he] at hb
  exact hb

end FormalDerivativeCollatz
