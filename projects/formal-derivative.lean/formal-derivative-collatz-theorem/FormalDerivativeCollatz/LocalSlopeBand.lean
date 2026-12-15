import FormalDerivativeCollatz.TranslatedVisits
import FormalDerivativeCollatz.InverseDerivative
import FormalDerivativeCollatz.PeriodicMass

/-! A translated interval controls scattered visits to a band of
formal slopes. The drift of the center is exactly the additive term. -/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {a x : ℕ → ℕ}

theorem periodic_interval_count {s : Finset ℕ} {b r : ℕ}
    (hs : s ⊆ Ico b (b+32^r)) (hp : ∀ n ∈ s, Returns n) :
    s.card ≤ 31^r + 5*27^r :=
  translated_visit_bound s b r hs (periodic_visits_separated hp _)

theorem local_slope_count (h : ∀ i, 2^a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x)
    {s : Finset ℕ} {m L r : ℕ} {B W : ℝ} (hb : 0 ≤ B) (hw : 0 ≤ W)
    (ht : ∀ i ∈ s, m ≤ i ∧ i ≤ m+L)
    (hd : ∀ i ∈ s, B ≤ prefixSlope a i ∧ prefixSlope a i ≤ B+W)
    (hs : B * ((x (m+L) : ℝ) / prefixSlope a (m+L) - (x m : ℝ) / prefixSlope a m)
        + W * ((x (m+L) : ℝ) / prefixSlope a (m+L)) < (32:ℝ)^r) :
    s.card ≤ 31^r + 5*27^r := by
  let Y := fun i => (x i : ℝ) / prefixSlope a i
  have hy (i : ℕ) : 0 ≤ Y i := div_nonneg (by positivity) (prefixSlope_pos _ _).le
  have he (i : ℕ) : prefixSlope a i * Y i = (x i : ℝ) :=
    mul_div_cancel₀ _ (prefixSlope_pos _ _).ne'
  have hmono : Monotone Y := monotone_nat_of_le_succ fun i => by
    unfold Y
    rw [normalized_step h]
    have := prefixSlope_pos a i
    exact le_add_of_nonneg_right (by positivity)
  let b := ⌈B * Y m⌉₊
  have hsub : s.image x ⊆ Ico b (b+32^r) := by
    intro y hy'
    obtain ⟨i,hm,rfl⟩ := mem_image.mp hy'
    obtain ⟨hl,hu⟩ := ht i hm
    obtain ⟨hd₁,hd₂⟩ := hd i hm
    apply mem_Ico.mpr
    constructor
    · apply Nat.ceil_le.mpr
      exact (mul_le_mul hd₁ (hmono hl) (hy _) (prefixSlope_pos _ _).le).trans_eq (he i)
    · have hc : B * Y m ≤ (b:ℝ) := Nat.le_ceil _
      have hh := (he i).symm.le.trans (mul_le_mul hd₂ (hmono hu) (hy i) (by positivity))
      change B * (Y (m+L) - Y m) + W * Y (m+L) < (32:ℝ)^r at hs
      exact_mod_cast (show (x i : ℝ) < (b:ℝ)+32^r by linarith only [hh,hc,hs])
  have hr := translated_visit_bound _ b r hsub (odd_visits_separated h ho hi s _)
  rwa [card_image_of_injective _ hi] at hr

theorem slope_floor_count (h : ∀ i, 2^a i * x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x)
    {s : Finset ℕ} {m L r : ℕ} {B W : ℝ} (hb : 0 ≤ B) (hw : 0 ≤ W)
    (hf : ∀ j, m ≤ j → j ≤ m+L → B ≤ prefixSlope a j)
    (ht : ∀ i ∈ s, m ≤ i ∧ i ≤ m+L)
    (hd : ∀ i ∈ s, prefixSlope a i ≤ B+W)
    (hs : (L:ℝ)/3 + W * ((x (m+L) : ℝ) / prefixSlope a (m+L)) < (32:ℝ)^r) :
    s.card ≤ 31^r + 5*27^r := by
  apply local_slope_count h ho hi hb hw ht
    (fun i hi' => ⟨hf i (ht i hi').1 (ht i hi').2,hd i hi'⟩)
  have aux (d : ℕ) (hl : d ≤ L) :
      B * ((x (m+d) : ℝ) / prefixSlope a (m+d) - (x m : ℝ) / prefixSlope a m)
      ≤ (d:ℝ)/3 := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hn := ih (by omega)
      have hh : B * (prefixSlope a (m+d))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv,div_le_iff₀ (prefixSlope_pos _ _),one_mul]
        exact hf _ (by omega) (by omega)
      rw [← Nat.add_assoc,normalized_step h,Nat.cast_succ]
      linarith only [hn,hh]
  linarith only [aux L le_rfl,hs]

end FormalDerivativeCollatz
