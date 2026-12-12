import FormalDerivativeSylvester.EulerFirstMax

/-!
# Positive solutions of (s+1)x² - s y² = 1

The difference d = y-x gives a smaller solution with coordinates z
and d-z. The recurrence uses s = t-1 to avoid truncated coefficients.
-/

namespace FormalDerivativeSylvester.EulerSupplier

def pellPair (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | n+1 =>
    let (x,y) := pellPair s n
    ((2*s+1)*x + 2*s*y, 2*(s+1)*x + (2*s+1)*y)

theorem pell_step (s n : ℕ) :
    pellPair s (n+1) = ((2*s+1)*(pellPair s n).1 + 2*s*(pellPair s n).2,
      2*(s+1)*(pellPair s n).1 + (2*s+1)*(pellPair s n).2) := by
  rw [pellPair]

theorem pell_descent {s x y : ℕ} (hs : 0 < s) (hx : 1 < x) (hy : 0 < y)
    (he : (s+1)*x^2 = s*y^2+1) :
    ∃ z w : ℕ, 0 < z ∧ z < x ∧ 0 < w ∧ (s+1)*z^2 = s*w^2+1 ∧
      x = (2*s+1)*z+2*s*w ∧ y = 2*(s+1)*z+(2*s+1)*w := by
  have hxy : x < y := by
    by_contra! h
    have hle := Nat.mul_le_mul_left s (Nat.pow_le_pow_left h 2)
    nlinarith
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hxy.le
  have hd0 : 0 < d := by omega
  have hz0 : 2*s*d < x := by
    rw [hd] at he
    by_contra! h
    have hi := Nat.mul_le_mul_left x h
    nlinarith [Nat.zero_le (s*d^2)]
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hz0.le
  have hz1 : 0 < z := by omega
  have hz2 : z < x := by have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hs) hd0; omega
  have hid : x*z = s*d^2+1 := by
    rw [hd] at he
    linear_combination he - x*hz
  have hzd : z < d := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left x h
    have h2 := Nat.mul_le_mul_left d h
    have h3 : 0 < s*d^2 := Nat.mul_pos hs (pow_pos hd0 2)
    rw [hz] at h1 hid
    nlinarith [Nat.one_le_pow 2 d hd0]
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hzd.le
  refine ⟨z,w,hz1,hz2,by omega,?_,?_,?_⟩
  · rw [hz,hw] at hid
    nlinarith
  · rw [hz,hw]
    ring
  · rw [hd,hz,hw]
    ring

theorem pell_all {s x y : ℕ} (hs : 0 < s) (hx : 0 < x) (hy : 0 < y)
    (he : (s+1)*x^2 = s*y^2+1) : ∃ n, pellPair s n = (x,y) := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases h : x = 1
    · subst x
      have hy1 : y = 1 := by
        have h1 : s * y^2 = s * 1 := by simpa using he.symm
        have := Nat.eq_of_mul_eq_mul_left hs h1
        nlinarith
      exact ⟨0,by rw [hy1];rfl⟩
    obtain ⟨z,w,hz,hzx,hw,hzw,he1,he2⟩ := pell_descent hs (by omega : 1 < x) hy he
    obtain ⟨n,hn⟩ := ih z hzx hz hw hzw
    exact ⟨n+1,by rw [pell_step,hn,he1,he2]⟩

end FormalDerivativeSylvester.EulerSupplier
