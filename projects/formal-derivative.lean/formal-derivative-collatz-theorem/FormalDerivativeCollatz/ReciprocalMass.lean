import FormalDerivativeCollatz.VisitCount
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# 轨道高处的倒数总量

以 32 的幂分层。低奇步数降到较短的区间，且同一轨道的时间平移不能
合并不同的点。对每层求和后代价按 31/32 几何衰减，与轨道长度无关。
-/

namespace FormalDerivativeCollatz

open Finset Function
set_option autoImplicit false
set_option maxHeartbeats 700000

def ShiftSeparated (s : Finset ℕ) : Prop :=
  ∀ k : ℕ, Set.InjOn (shortcut^[k]) (s : Set ℕ)

theorem ShiftSeparated.mono {s t : Finset ℕ} (h : ShiftSeparated s) (ht : t ⊆ s) :
    ShiftSeparated t := fun k => (h k).mono ht

theorem shell_reciprocal_bound {s : Finset ℕ} (hi : ShiftSeparated s) (p : ℕ)
    (hl : ∀ n ∈ s, 32 ^ p ≤ n) (hu : ∀ n ∈ s, n < 32 ^ (p+1)) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ 93 * (31/32 : ℝ) ^ p := by
  have hc := shortcut_visit_bound s (p+1) (fun n hn => mem_range.mpr (hu n hn)) (hi _)
  calc
    _ ≤ ∑ _n ∈ s, ((32 : ℝ) ^ p)⁻¹ := by
      apply sum_le_sum
      intro n hn
      apply (inv_le_inv₀ (by exact_mod_cast lt_of_lt_of_le (by positivity : 0 < (32:ℕ)^p) (hl n hn))
        (by positivity)).mpr
      exact_mod_cast hl n hn
    _ = (s.card : ℝ) * ((32 : ℝ) ^ p)⁻¹ := by simp
    _ ≤ (3 * (31 : ℝ) ^ (p+1)) * ((32 : ℝ) ^ p)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by rw [pow_succ,div_pow]; ring

private theorem finite_shells (d p : ℕ) {s : Finset ℕ} (hi : ShiftSeparated s)
    (hl : ∀ n ∈ s, 32 ^ p ≤ n) (hu : ∀ n ∈ s, n < 32 ^ (p+d)) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ 2976 * (31/32 : ℝ) ^ p := by
  induction d generalizing s p with
  | zero =>
    have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn =>
      (hu n hn).not_ge (hl n hn)
    rw [hs,sum_empty]
    positivity
  | succ d ih =>
    let t := s.filter fun n => n < 32 ^ (p+1)
    have ht : t ⊆ s := filter_subset _ _
    have hu' : ∀ n ∈ s \ t, n < 32 ^ (p+1+d) := by
      rw [show p+1+d = p+d.succ by omega]
      exact fun n hn => hu n (mem_sdiff.mp hn).1
    have h₁ := shell_reciprocal_bound (hi.mono ht) p (fun n hn => hl n (ht hn))
      (fun _ hn => (mem_filter.mp hn).2)
    have h₂ := ih (p+1) (hi.mono sdiff_subset) (fun n hn => by
      obtain ⟨hm,hnt⟩ := mem_sdiff.mp hn
      exact le_of_not_gt (fun h => hnt (mem_filter.mpr ⟨hm,h⟩))) hu'
    rw [← sum_sdiff ht]
    exact (add_le_add h₂ h₁).trans_eq (by rw [pow_succ]; ring)

theorem separated_reciprocal_bound {s : Finset ℕ} (hi : ShiftSeparated s)
    (p : ℕ) (hl : ∀ n ∈ s, 32 ^ p ≤ n) :
    ∑ n ∈ s, (n : ℝ)⁻¹ ≤ 2976 * (31/32 : ℝ) ^ p := by
  refine finite_shells (s.sup id) p hi hl (fun n hn => ?_)
  have h : n ≤ s.sup id := le_sup (f := id) hn
  exact lt_of_le_of_lt (h.trans (Nat.le_add_left _ _)) (Nat.lt_pow_self (by decide))

end FormalDerivativeCollatz
