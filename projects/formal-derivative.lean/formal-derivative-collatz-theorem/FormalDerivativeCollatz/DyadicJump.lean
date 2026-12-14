import FormalDerivativeCollatz.DyadicSection

/-! On an escaping orbit, the last selected point up to a dyadic level
has all later selected slopes bounded below by any fixed c < 2,
once the level is large enough. Return times must be positive. -/

namespace FormalDerivativeCollatz

open Finset Function Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {x a : ℕ → ℕ}

theorem escape_slope_comparison (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {b c : ℝ} (hc : 0 < c) (hcb : c < b) :
    ∀ᶠ i in atTop, ∀ r, b*x i ≤ (x (i+r):ℝ) → c < prefixSlope (fun j => a (i+j)) r := by
  let L : ℝ := x 0 + (∑' j, (prefixSlope a j)⁻¹) / 3
  have hl : 0 < L := by
    have hp : (0:ℝ) < x 0 := by
      have := Nat.odd_iff.mp (ho 0)
      exact_mod_cast (show 0 < x 0 by omega)
    have hs : 0 ≤ ∑' j, (prefixSlope a j)⁻¹ :=
      tsum_nonneg fun i => (inv_pos.mpr (prefixSlope_pos _ _)).le
    unfold L
    positivity
  have hub (t : ℕ) : (x t:ℝ)/prefixSlope a t ≤ L := by
    rw [normalized_prefix h]
    exact add_le_add_right (div_le_div_of_nonneg_right
      ((inverse_slope_summable h ho hi).sum_le_tsum (range t)
        (fun i _ => (inv_pos.mpr (prefixSlope_pos _ _)).le)) (by norm_num)) _
  have ht := ((normalized_tendsto h ho hi).const_mul b).eventually
    (lt_mem_nhds (mul_lt_mul_of_pos_right hcb hl))
  filter_upwards [ht] with i hi'
  intro r hr
  have hs := mul_le_mul_of_nonneg_left (hub (i+r)) hc.le
  have h₁ : c*((x (i+r):ℝ)/prefixSlope a (i+r)) < b*((x i:ℝ)/prefixSlope a i) :=
    lt_of_le_of_lt hs hi'
  rw [← mul_div_assoc,← mul_div_assoc,prefixSlope_concat,mul_comm (prefixSlope a i),
    ← div_div] at h₁
  have hh := (div_lt_div_iff_of_pos_right (prefixSlope_pos a i)).mp h₁
  have hx : (0:ℝ) < x (i+r) := by
    have := Nat.odd_iff.mp (ho (i+r))
    exact_mod_cast (show 0 < x (i+r) by omega)
  have hm := (div_lt_iff₀ (prefixSlope_pos _ _)).mp (hh.trans_le hr)
  rw [mul_comm (x (i+r):ℝ)] at hm
  exact (mul_lt_mul_iff_left₀ hx).mp hm

theorem dyadic_level_gap {b : ℝ} (hb : 0 < b) (h₂ : b < 2) :
    ∃ B : ℕ, ∀ n ≥ B, DyadicSection n → b*n < 2*(dyadicBase n:ℝ) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (12*b/(2-b))
  obtain ⟨q,hq,hr⟩ := rotation_denominators_unbounded (max 6 M)
  have hh : 12*b < (q:ℝ)*(2-b) := (div_lt_iff₀ (by linarith : 0 < 2-b)).mp
    (hM.trans (by exact_mod_cast (show M < q by omega)))
  refine ⟨2^q*q^2,fun n hn hs => ?_⟩
  have hpos : 0 < n := by have := Nat.odd_iff.mp hs.1; omega
  have hd : (0:ℝ) < dyadicBase n := by unfold dyadicBase; positivity
  have hq' : (0:ℝ) < q := by exact_mod_cast hr.pos
  have he := hs.2.2 q (by omega) hr hn
  rw [← Nat.cast_lt (α := ℝ),Nat.cast_mul,Nat.cast_sub (dyadic_bounds hpos).1,
    Nat.cast_mul,Nat.cast_ofNat] at he
  apply (mul_lt_mul_iff_right₀ hq').mp
  nlinarith only [mul_lt_mul_of_pos_left he hb,mul_lt_mul_of_pos_right hh hd]

theorem escape_dyadic_jump (h : ∀ i, 2^a i*x (i+1) = 3*x i+1)
    (ho : ∀ i, Odd (x i)) (hi : Injective x) {c : ℝ} (hc : 0 < c) (h₂ : c < 2)
    (B N : ℕ) :
    ∃ i ≥ N, B ≤ x i ∧ DyadicSection (x i) ∧
      ∀ r > 0, DyadicSection (x (i+r)) → c < prefixSlope (fun j => a (i+j)) r := by
  classical
  obtain ⟨b,hcb,hb⟩ := exists_between h₂
  obtain ⟨M,hM⟩ := dyadic_level_gap (hc.trans hcb) hb
  obtain ⟨L,hL⟩ := eventually_atTop.1 (escape_slope_comparison h ho hi hc hcb)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hi.nat_tendsto_atTop.eventually_ge_atTop (max M B))
  obtain ⟨u,hu⟩ := dyadic_section.hit_after h ho (max (max K L) N)
  let t := max (max K L) N+u
  let A := 2*dyadicBase (x t)
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hi.nat_tendsto_atTop.eventually_ge_atTop A)
  let S := (range J).filter fun i => DyadicSection (x i) ∧ x i < A
  have hxt : x t < A := (dyadic_bounds (by have := Nat.odd_iff.mp (ho t); omega)).2
  have ht : t ∈ S :=
    mem_filter.mpr ⟨mem_range.mpr (lt_of_not_ge fun hj => hxt.not_ge (hJ t hj)),hu,hxt⟩
  let i := S.max' ⟨t,ht⟩
  have hti : t ≤ i := le_max' S t ht
  obtain ⟨_,hs,hxi⟩ := mem_filter.mp (show i ∈ S from S.max'_mem _)
  have hki : max M B ≤ x i := hK i (by unfold t at hti; omega)
  refine ⟨i,by unfold t at hti; omega,by omega,hs,fun r hr hd => ?_⟩
  apply hL i (by unfold t at hti; omega) r
  have hu' : A ≤ x (i+r) := by
    by_contra! he
    have hij : i+r < J := lt_of_not_ge fun hge => he.not_ge (hJ _ hge)
    have hh : i+r ≤ i := le_max' S _ (mem_filter.mpr ⟨mem_range.mpr hij,hd,he⟩)
    omega
  have hlogs : Nat.log 2 (x i) ≤ Nat.log 2 (x t) := by
    unfold A dyadicBase at hxi
    rw [← pow_succ'] at hxi
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow'
      (Nat.succ_ne_zero _) hxi)
  have hle : 2*dyadicBase (x i) ≤ x (i+r) :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hlogs)).trans hu'
  exact (hM _ (by omega : M ≤ x i) hs).le.trans (by exact_mod_cast hle)

def DyadicReturnBound (c : ℝ) : Prop :=
  ∃ B : ℕ, ∀ x a : ℕ → ℕ, (∀ i, 2^a i*x (i+1) = 3*x i+1) → (∀ i, Odd (x i)) →
    B ≤ x 0 → DyadicSection (x 0) → ∃ r > 0, DyadicSection (x r) ∧ prefixSlope a r ≤ c

theorem no_escape_iff_dyadic_return_bound {c : ℝ} (hc : 1 ≤ c) (h₂ : c < 2) :
    NoSummableEscape ↔ DyadicReturnBound c := by
  constructor
  · intro hn
    refine ⟨0,fun x a h ho _ hs => ?_⟩
    obtain ⟨r,hr,hl⟩ := no_escape_iff_dyadic_contraction.mp hn x a h ho hs
    refine ⟨r,?_,hr,hl.le.trans hc⟩
    exact Nat.pos_of_ne_zero (by rintro rfl; simp [prefixSlope] at hl)
  · rintro ⟨B,hB⟩ x a h ho hs
    have hi := (injective_iff_inverse_slope_summable h ho).mpr hs
    obtain ⟨i,_,hx,hd,he⟩ := escape_dyadic_jump h ho hi (zero_lt_one.trans_le hc) h₂ B 0
    obtain ⟨r,hr,hd',hle⟩ := hB (fun j => x (i+j)) (fun j => a (i+j))
      (fun j => by rw [← add_assoc]; exact h _) (fun _ => ho _) hx hd
    exact (he r hr hd').not_ge hle

end FormalDerivativeCollatz
