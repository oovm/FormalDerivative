import FormalDerivativeRiemann.EulerRationalSquared

/-!
# 奇数层全空与 Euler 次数权重不相容
-/

namespace FormalDerivativeRiemann.GeneralFunctionField

open Finset
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem even_growth_iterate {A : ℕ → ℕ} {t M : ℕ}
    (h : ∀ i ≥ M, A i * t ≤ A (i+1)) {k : ℕ} (hk : M ≤ k) (l : ℕ) :
    A k * t^l ≤ A (k+l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right t ih).trans (h _ (by omega))

/-- 即便前段任意，尾段主项至多为 3/2 而导数权重为 2，恒等式仍不可能成立。 -/
theorem impossible_even_convolution (A B : ℕ → ℕ) (t M : ℕ) (ht : 1 ≤ t)
    (ha : 0 < A M) (hg : ∀ i ≥ M, A i * t ≤ A (i+1))
    (hb : ∀ i ≥ M, 2 * B i ≤ 3 * t^i)
    (he : ∀ n : ℕ, 2*n*A n = ∑ i ∈ range n, B (i+1) * A (n-(i+1))) : False := by
  let U := 1 + (∑ k ∈ range M, A k) * t^M
  let V := 3 + ∑ k ∈ range M, 2 * B k
  let W := U*V
  let L := 2*M*W+1
  let n := M+L+M
  have hn : M ≤ n := by unfold n; omega
  have hnA : 0 < A n := by
    have h' := even_growth_iterate hg (le_refl M) (n-M)
    rw [Nat.add_sub_of_le hn] at h'
    exact lt_of_lt_of_le (Nat.mul_pos ha (pow_pos ht _)) h'
  have hba (k l : ℕ) (hkl : k+l = n) : A k * t^l ≤ U * A n := by
    by_cases hk : M ≤ k
    · have h := even_growth_iterate hg hk l
      rw [hkl] at h
      exact h.trans (Nat.le_mul_of_pos_left _ (by unfold U; omega))
    have hu : A k ≤ ∑ j ∈ range M, A j :=
      single_le_sum (f := A) (fun j _ => Nat.zero_le _) (mem_range.mpr (by omega))
    have hp : t^(n-M) ≤ A n := by
      have h := even_growth_iterate hg (le_refl M) (n-M)
      rw [Nat.add_sub_of_le hn] at h
      exact (Nat.le_mul_of_pos_left _ ha).trans h
    have hpow : t^l ≤ t^M * A n := by
      apply le_trans (Nat.pow_le_pow_right ht (show l ≤ M + (n-M) by omega))
      rw [pow_add]
      exact Nat.mul_le_mul_left _ hp
    apply le_trans (Nat.mul_le_mul hu hpow)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold U; omega)
  have hbb (l : ℕ) : 2 * B l ≤ V * t^l := by
    by_cases hl : M ≤ l
    · exact (hb l hl).trans (Nat.mul_le_mul_right _ (by unfold V; omega))
    have h : 2 * B l ≤ ∑ j ∈ range M, 2 * B j :=
      single_le_sum (f := fun j => 2 * B j) (fun j _ => Nat.zero_le _) (mem_range.mpr (by omega))
    exact (show 2 * B l ≤ V by unfold V; omega).trans (Nat.le_mul_of_pos_right _ (pow_pos ht _))
  let f := fun i : ℕ => 2 * (B (i+1) * A (n-(i+1)))
  have hw (i : ℕ) (hi : i < n) : f i ≤ W * A n := by
    unfold f W
    rw [← mul_assoc]
    calc
      _ ≤ (V * t^(i+1)) * A (n-(i+1)) := Nat.mul_le_mul_right _ (hbb _)
      _ = V * (A (n-(i+1)) * t^(i+1)) := by ring
      _ ≤ V * (U * A n) := Nat.mul_le_mul_left _ (hba _ _ (by omega))
      _ = _ := by ring
  have hmid (i : ℕ) (hi : i ∈ range L) : f (M+i) ≤ 3 * A n := by
    have hil := mem_range.mp hi
    let l := M+i+1
    have hk : M ≤ n-l := by unfold n l; omega
    have hl : M ≤ l := by unfold l; omega
    have hh := even_growth_iterate hg hk l
    rw [Nat.sub_add_cancel (show l ≤ n by unfold n l; omega)] at hh
    change 2 * (B l * A (n-l)) ≤ _
    rw [← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ (hb l hl))
    rw [mul_assoc, mul_comm (t^l)]
    exact Nat.mul_le_mul_left _ hh
  have hs : ∑ i ∈ range n, f i ≤ M * (W * A n) + L * (3 * A n) + M * (W * A n) := by
    change ∑ i ∈ range (M+L+M), f i ≤ _
    rw [sum_range_add, sum_range_add]
    apply Nat.add_le_add
    · apply Nat.add_le_add
      · simpa using (sum_le_sum (s := range M) (g := fun _ => W * A n)
          (fun i hi => hw i (by have := mem_range.mp hi; unfold n; omega)))
      · simpa using (sum_le_sum hmid)
    · simpa using (sum_le_sum (s := range M) (g := fun _ => W * A n)
        (fun i hi => hw (M+L+i) (by have := mem_range.mp hi; unfold n; omega)))
  have hstrict : 2*M*W+3*L < 4*n := by unfold n L; omega
  have hlt := Nat.mul_lt_mul_of_pos_right hstrict hnA
  unfold f at hs
  rw [← mul_sum, ← he] at hs
  nlinarith only [hs, hlt]

end FormalDerivativeRiemann.GeneralFunctionField
