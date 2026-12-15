import FormalDerivativeCollatz.CoupledInverseWeights

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Classical
noncomputable section

variable {P : ℕ → Prop} {y z a b : ℕ}

theorem invChild_step (ha : 0 < a) (h : invAllowed y a) :
    2^a*y = 3*invChild y a+1 ∧ Odd (invChild y a) ∧ invChild y a % 3 ≠ 0 := by
  have he : 2^a*y%2 = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_succ',mul_assoc]
    omega
  unfold invAllowed at h
  unfold invChild
  rw [Nat.odd_iff]
  omega

theorem invChild_color (hp : OrbitInvariant P) (ha : 0 < a) (h : invAllowed y a) :
    P (invChild y a) ↔ P y := by
  obtain ⟨hs,ho,_⟩ := invChild_step ha h
  rw [color_odd hp (Nat.odd_iff.mp ho),← hs,dyadic_color hp]

theorem invChild_unique (hy : Odd y) (hz : Odd z) (ha : 0 < a) (hb : 0 < b)
    (h : invAllowed y a) (g : invAllowed z b) (he : invChild y a = invChild z b) :
    y = z ∧ a = b := by
  have hs := (invChild_step ha h).1
  rw [he,← (invChild_step hb g).1] at hs
  have e := odd_successor_unique hy hz hs
  subst z
  have := Nat.odd_iff.mp hy
  have ht := Nat.eq_of_mul_eq_mul_right (show 0 < y by omega) hs
  exact ⟨rfl,Nat.pow_right_injective (by decide : 1 < 2) ht⟩

def invSize (x : ℕ) : ℝ := (x : ℝ) ^ ((2:ℝ)/3)

theorem invSize_cube (x : ℕ) : invSize x ^ 3 = (x:ℝ)^2 := by
  unfold invSize
  rw [← Real.rpow_mul_natCast (by positivity),show (2:ℝ)/3*↑(3:ℕ) = ↑(2:ℕ) by norm_num,
    Real.rpow_natCast]

theorem invSize_pos {x : ℕ} (hx : 0 < x) : 0 < invSize x := by
  unfold invSize
  positivity

theorem invChild_size (y a : ℕ) (ha : a ≤ 18) :
    (invFactor a:ℝ) * invSize (invChild y a) ≤ 10000 * invSize y := by
  apply (pow_le_pow_iff_left₀ (by unfold invSize; positivity)
    (by unfold invSize; positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [mul_pow,mul_pow,invSize_cube,invSize_cube]
  have hn : 3 * invChild y a ≤ 2^a*y := by unfold invChild; omega
  have hc : (invFactor a)^3 * (invChild y a)^2 ≤ 10000^3 * y^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^2 by decide)
    calc
      _ = invFactor a ^ 3 * (3 * invChild y a)^2 := by ring
      _ ≤ invFactor a ^ 3 * (2^a*y)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
      _ = invFactor a ^ 3 * (2^a)^2 * y^2 := by ring
      _ ≤ 10000^3 * 3^2 * y^2 := Nat.mul_le_mul_right _ (invFactor_cube a ha)
      _ = _ := by ring
  exact_mod_cast hc

end

end FormalDerivativeCollatz.Coupling
