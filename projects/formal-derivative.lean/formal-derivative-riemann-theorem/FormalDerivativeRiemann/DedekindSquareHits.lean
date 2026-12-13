import FormalDerivativeRiemann.DedekindValueSimple

/-!
# 平方整除在原样本中的稀疏性
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem residueRootCount_square_le {P : ℤ[X]} {p : ℕ} (hp : p.Prime)
    (hs : SimpleValuePrime P p) : residueRootCount P (p^2) ≤ residueRootCount P p := by
  rw [← valueHits_period P (pow_pos hp.pos _ : 0 < p^2),← valueHits_period P hp.pos]
  unfold valueHits
  rw [← card_filter,← card_filter]
  refine card_le_card_of_injOn (fun k => k % p) ?_ ?_
  · intro k hk
    obtain ⟨_,h⟩ := mem_filter.mp hk
    rw [Nat.cast_pow] at h
    have h₁ := (dvd_pow_self (p:ℤ) (by decide : 2 ≠ 0)).trans h
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),?_⟩
    rw [value_dvd_iff_root] at h₁ ⊢
    simpa only [ZMod.natCast_mod] using h₁
  · intro a ha b hb he
    obtain ⟨ha,h₁⟩ := mem_filter.mp ha
    obtain ⟨hb,h₂⟩ := mem_filter.mp hb
    rw [Nat.cast_pow] at h₁ h₂
    have he' : (p:ℤ) ∣ (b:ℤ)-a :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (show a ≡ b [MOD p] from he))
    have h := square_root_congr hp hs h₁ h₂ he'
    rw [← Nat.cast_pow] at h
    have he₂ : a % p^2 = b % p^2 := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr h)
    rwa [Nat.mod_eq_of_lt (mem_range.mp ha),Nat.mod_eq_of_lt (mem_range.mp hb)] at he₂

theorem square_hits_le {P : ℤ[X]} {p N : ℕ} (hp : p.Prime) (hs : SimpleValuePrime P p)
    (hN : p^2 ≤ N) : p * valueHits P (p^2) N ≤ 4 * valueHits P p N := by
  have h₁ := (valueHits_bounds P (show 0 < p^2 from pow_pos hp.pos _) N).2
  have h₂ := (valueHits_bounds P hp.pos N).1
  have h₃ : 2*p ≤ N := (by nlinarith [hp.two_le] : 2*p ≤ p^2).trans hN
  have h₄ := Nat.mul_le_mul_right (residueRootCount P p) h₃
  have h₅ := h₁.trans (Nat.mul_le_mul
    (show N + p^2 ≤ 2*N by omega) (residueRootCount_square_le hp hs))
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  nlinarith only [h₂,h₄,h₅]

end FormalDerivativeRiemann.Dedekind
