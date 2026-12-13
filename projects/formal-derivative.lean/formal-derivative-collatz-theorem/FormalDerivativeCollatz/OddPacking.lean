import FormalDerivativeCollatz.Word

/-!
# 互异奇输入上的加一修正

一步的实际倍率与输入偏导之比为 (3x+1)/(3x)。取六次方后，局部修正
可由间距二的相邻端点之比控制。只按大小排列输入，不改变实际迭代的顺序。
-/

namespace FormalDerivativeCollatz

/-- 自然数形式保留了下端点为零的退化情形，无需除法。 -/
theorem correction_six_le (m x : ℕ) (hx : m < x) :
    m * (3 * x + 1) ^ 6 ≤ (m + 2) * (3 * x) ^ 6 := by
  obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
  have h : z * (3 * (z + 1) + 1) ^ 6 ≤ (z + 2) * (3 * (z + 1)) ^ 6 := by
    have e : (z + 2) * (3 * (z + 1)) ^ 6 =
        z * (3 * (z + 1) + 1) ^ 6 +
          (1458 + 5381 * z + 7812 * z ^ 2 + 5535 * z ^ 3 + 1890 * z ^ 4 + 243 * z ^ 5) := by ring
    rw [e]
    exact Nat.le_add_right _ _
  have hd := Nat.mul_le_mul_left (z - m)
    (Nat.pow_le_pow_left (Nat.le_succ (3 * (z + 1))) 6)
  rw [Nat.sub_mul, Nat.sub_mul, Nat.succ_eq_add_one] at hd
  have hm : m ≤ z := by omega
  have h₁ := Nat.mul_le_mul_right ((3 * (z + 1) + 1) ^ 6) hm
  have h₂ := Nat.mul_le_mul_right ((3 * (z + 1)) ^ 6) hm
  simp only [Nat.succ_eq_add_one, Nat.add_mul] at h ⊢
  omega

/-- 对任意互异奇数集，所有加一修正的六次幂之积至多为 (m+2|s|)/m（m>0）。 -/
theorem odd_correction_product (s : Finset ℕ) (m : ℕ)
    (hs : ∀ x ∈ s, Odd x ∧ m < x) :
    m * (∏ x ∈ s, (3 * x + 1) ^ 6) ≤
      (m + 2 * s.card) * (∏ x ∈ s, (3 * x) ^ 6) := by
  induction s using Finset.induction_on_min generalizing m with
  | empty => simp
  | insert x s hmin ih =>
    have hx := hs x (Finset.mem_insert_self _ _)
    have hxs : x ∉ s := fun h => (lt_irrefl x) (hmin x h)
    have htail : ∀ y ∈ s, Odd y ∧ m + 2 < y := by
      intro y hy
      obtain ⟨hodd, -⟩ := hs y (Finset.mem_insert_of_mem hy)
      refine ⟨hodd, ?_⟩
      obtain ⟨a, ha⟩ := hx.1
      obtain ⟨b, hb⟩ := hodd
      have := hmin y hy
      omega
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs,
      ← mul_assoc]
    refine (Nat.mul_le_mul_right _ (correction_six_le m x hx.2)).trans ?_
    have h := Nat.mul_le_mul_left ((3 * x) ^ 6) (ih (m + 2) htail)
    convert h using 1 <;> ring

end FormalDerivativeCollatz
