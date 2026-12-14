import FormalDerivativeCollatz.MinimumWindow
import FormalDerivativeCollatz.BlockCount

/-!
# 共同段的长度与从最小值到达两端的时间

只使用共同段上的真实递推。两个最小值可以出现在不同的时刻。
-/

namespace FormalDerivativeCollatz
open Finset
set_option autoImplicit false

variable {x y a b : ℕ → ℕ} {L T m : ℕ}

/-- 同一段的指数相等，终点差非零时较大终点至少为三的段长次幂。 -/
theorem match_end_height
    (hx : ∀ j, 2^a j * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^b j * y (j+1) = 3*y j+1)
    (hw : ∀ j < L, a j = b j) (hne : x L ≠ y L) :
    3^L ≤ max (x L) (y L) := by
  have h := match_endpoint_difference hx hy L hw
  have hm : x L ≡ y L [MOD 3^L] := by
    apply modEq_of_mul_left_cancel ((coprime_two_pow_three (∑ j ∈ range L, a j)).pow_right L)
    have he := congrArg (fun n : ℕ => n % 3^L) h
    rw [Nat.ModEq]
    simpa only [Nat.add_mul_mod_self_left] using he.symm
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := hm.add_le_of_lt hlt
    omega
  · have := hm.symm.add_le_of_lt hlt
    omega

/-- 一条奇数轨道在给定步数内从 m 到达指定终点。 -/
def ReachedWithin (m t z : ℕ) : Prop :=
  ∃ (p e : ℕ → ℕ) (j : ℕ), p 0 = m ∧ p j = z ∧ j ≤ t ∧
    (∀ i, 2^e i * p (i+1) = 3*p i+1) ∧ ∀ i, Odd (p i)

theorem ReachedWithin.bound {z : ℕ} (h : ReachedWithin m T z) :
    2^T * (z+1) ≤ 3^T * (m+1) := by
  obtain ⟨p,e,j,h0,hj,ht,hp,ho⟩ := h
  rw [← h0, ← hj]
  exact shifted_orbit_envelope p e hp ho T j ht

/-- 两个终点都可从 m 在 T+L 步内到达，则完整消去共同段的三幂。 -/
theorem match_gap_budget
    (hx : ∀ j, 2^a j * x (j+1) = 3*x j+1)
    (hy : ∀ j, 2^b j * y (j+1) = 3*y j+1)
    (hw : ∀ j < L, a j = b j) (hne : x L ≠ y L)
    (hs : ReachedWithin m (T+L) (x L)) (ht : ReachedWithin m (T+L) (y L)) :
    2^(T+L) ≤ 3^T * (m+1) := by
  have hl := match_end_height hx hy hw hne
  have hm : 2^(T+L) * 3^L ≤ 3^(T+L) * (m+1) := by
    rcases le_total (x L) (y L) with h | h
    · rw [max_eq_right h] at hl
      exact (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hl)).trans ht.bound
    · rw [max_eq_left h] at hl
      exact (Nat.mul_le_mul_left _ (Nat.le_succ_of_le hl)).trans hs.bound
  rw [pow_add (3 : ℕ), mul_right_comm (3^T)] at hm
  exact Nat.le_of_mul_le_mul_right hm (by positivity)

/-- 两段共用一份时间上界，补足剩余时间时使用 2 ≤ 3。 -/
theorem two_gap_budget {L₁ L₂ T₁ T₂ R : ℕ}
    (h₁ : 2^(T₁+L₁) ≤ 3^T₁ * (m+1)) (h₂ : 2^(T₂+L₂) ≤ 3^T₂ * (m+1))
    (ht : T₁+T₂ ≤ R) : 2^(R+(L₁+L₂)) ≤ 3^R * (m+1)^2 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  calc
    _ = 2^(T₁+L₁) * 2^(T₂+L₂) * 2^s := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ (3^T₁ * (m+1)) * (3^T₂ * (m+1)) * 3^s :=
      Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (Nat.pow_le_pow_left (by decide) s)
    _ = _ := by rw [pow_add (3 : ℕ), pow_add (3 : ℕ)]; ring

end FormalDerivativeCollatz
