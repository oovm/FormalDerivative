import FormalDerivativeCollatz.RecordEnvelope

/-! The log-height gained at records which later admit a derivative
contraction is summable. Charge a whole set of records only once. -/

namespace FormalDerivativeCollatz

open Filter Function Finset Real
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {x a : ℕ → ℕ} {m d : ℕ → ℝ} {i j p : ℕ}

theorem record_telescope (f : ℕ → ℝ) (hij : i ≤ j) :
    ∑ k ∈ Ico i j, (f (k+1) - f k) = f j - f i := by
  rw [sum_Ico_eq_sub _ hij,sum_range_sub f,sum_range_sub f]
  ring

theorem log_addition_budget (h : ∀ k, 2 ^ a k * x (k+1) = 3*x k+1)
    (ho : ∀ k, Odd (x k)) (hi : Injective x)
    (hp : ∀ k ≥ i, 32^p ≤ x k) (hij : i ≤ j) :
    (oddLog x j - slopeLog a j) - (oddLog x i - slopeLog a i) ≤
      992*(31/32:ℝ)^p := by
  let e := fun k => oddLog x k - slopeLog a k
  have hs := odd_reciprocal_tail h ho hi (Ico i j) p (fun k hk => hp k (mem_Ico.mp hk).1)
  calc
    _ = ∑ k ∈ Ico i j, (e (k+1) - e k) := (record_telescope e hij).symm
    _ ≤ ∑ k ∈ Ico i j, (x k:ℝ)⁻¹ / 3 := by
      apply sum_le_sum
      intro k _
      rw [show e (k+1) - e k = _ from addition_log_step h ho k]
      refine (log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [add_sub_cancel_left,one_div,mul_inv_rev,div_eq_mul_inv]
    _ ≤ _ := by rw [← sum_div]; linarith

theorem record_gap_budget (h : ∀ k, 2 ^ a k * x (k+1) = 3*x k+1)
    (ho : ∀ k, Odd (x k)) (hi : Injective x)
    (hm : TailFloor (oddLog x) m) (hd : TailFloor (slopeLog a) d)
    (hp : ∀ k ≥ i, 32^p ≤ x k) (hij : i ≤ j) :
    0 ≤ (m j - m i) - (d j - d i) ∧
    (m j - m i) - (d j - d i) ≤ 992*(31/32:ℝ)^p := by
  obtain ⟨k,hk,hl,hu⟩ := hm.gap_control hd (addition_log_mono h ho) i j hij
  exact ⟨hl,hu.trans (log_addition_budget h ho hi hp (hij.trans hk))⟩

def AdmitsContraction (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ r, prefixSlope (fun k => a (i+k)) r < 1

theorem contraction_flat (hd : TailFloor (slopeLog a) d) (hc : AdmitsContraction a i) :
    d (i+1) = d i := by
  obtain ⟨r,hr⟩ := hc
  apply le_antisymm _ (hd.mono (Nat.le_succ i))
  by_contra! hlt
  have ht := (hd i).2 (i+r) (by omega)
  rw [hd.active hlt] at ht
  have hl : prefixSlope a (i+r) < prefixSlope a i := by
    rw [prefixSlope_concat]
    exact mul_lt_of_lt_one_right (prefixSlope_pos _ _) hr
  exact ht.not_gt (log_lt_log (prefixSlope_pos _ _) hl)

theorem contracting_record_budget (h : ∀ k, 2 ^ a k * x (k+1) = 3*x k+1)
    (ho : ∀ k, Odd (x k)) (hi : Injective x)
    (hm : TailFloor (oddLog x) m) (hp : ∀ k ≥ i, 32^p ≤ x k)
    (S : Finset ℕ) (hs : ∀ k ∈ S, i ≤ k ∧ AdmitsContraction a k) :
    ∑ k ∈ S, (m (k+1) - m k) ≤ 992*(31/32:ℝ)^p := by
  obtain ⟨_,d,_,hd,_,_⟩ := escape_log_floors h ho hi
  let e := fun k => m k - d k
  let j := i + S.sup id + 1
  have hij : i ≤ j := by unfold j; omega
  have hsub : S ⊆ Ico i j := by
    intro k hk
    have ht : k ≤ S.sup id := le_sup (f := id) hk
    exact mem_Ico.mpr ⟨(hs _ hk).1,by unfold j; omega⟩
  have hmon : Monotone e := hm.gap_mono hd (addition_log_mono h ho)
  calc
    _ = ∑ k ∈ S, (e (k+1) - e k) := by
      apply sum_congr rfl
      intro k hk
      unfold e
      rw [contraction_flat hd (hs _ hk).2]
      ring
    _ ≤ ∑ k ∈ Ico i j, (e (k+1) - e k) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sub_nonneg.mpr (hmon (Nat.le_succ k)))
    _ = e j - e i := record_telescope _ hij
    _ = (m j - m i) - (d j - d i) := by unfold e; ring
    _ ≤ _ := (record_gap_budget h ho hi hm hd hp hij).2

theorem contracting_record_summable (h : ∀ k, 2 ^ a k * x (k+1) = 3*x k+1)
    (ho : ∀ k, Odd (x k)) (hi : Injective x)
    (hm : TailFloor (oddLog x) m) :
    Summable (({k | AdmitsContraction a k} : Set ℕ).indicator
      (fun k => m (k+1) - m k)) := by
  classical
  refine summable_of_sum_le (c := 992) (fun k => Set.indicator_nonneg
    (fun j _ => sub_nonneg.mpr (hm.mono (Nat.le_succ j))) k) (fun S => ?_)
  rw [sum_indicator_eq_sum_filter]
  have hp (k : ℕ) (_ : 0 ≤ k) : 32^0 ≤ x k := by
    have := Nat.odd_iff.mp (ho k)
    rw [pow_zero]
    omega
  simpa only [pow_zero,mul_one] using contracting_record_budget h ho hi hm hp
    (S.filter (fun k => k ∈ ({t | AdmitsContraction a t} : Set ℕ)))
    (fun k hk => ⟨Nat.zero_le _,(mem_filter.mp hk).2⟩)

end FormalDerivativeCollatz
