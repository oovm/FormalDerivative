import FormalDerivativeRiemann.DedekindSquareHits
import FormalDerivativeRiemann.DedekindHitWeight

/-!
# 原区间相对于窗口中任一素数的大小与赋值上界
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem window_power_bounds {c n p : ℕ} (hc : 6 ≤ c) (hp : p ∈ momentWindow c n) :
    p ≤ 2^n ∧ 2^n ≤ p^(c+2) := by
  have h₆ : (6:ℝ) ≤ c := by exact_mod_cast hc
  obtain ⟨h₁,h₂,h₃⟩ := (mem_momentWindow (by linarith : (4:ℝ) < c) n p).mp hp
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr h₁
  have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast h₁)
  constructor
  · suffices (p:ℝ) ≤ 2^n by exact_mod_cast this
    rw [← Real.log_le_log_iff hpos (by positivity),Real.log_pow]
    nlinarith
  · suffices (2:ℝ)^n ≤ (p:ℝ)^(c+2) by exact_mod_cast this
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow,
      Nat.cast_add,Nat.cast_ofNat]
    exact h₂

theorem sampleLength_bounds {c n p : ℕ} (hc : 6 ≤ c) (h : p.Prime)
    (hp : p ∈ momentWindow c n) : p^2 ≤ sampleLength c n ∧ sampleLength c n ≤ p^(2*(c+2)+3) := by
  have hu : (momentWindow c n).sup id ≤ 2^n :=
    Finset.sup_le fun _ hm => (window_power_bounds hc hm).1
  have he : p ≤ (momentWindow c n).sup id := Finset.le_sup (f := id) hp
  obtain ⟨hl,hh⟩ := window_power_bounds hc hp
  rw [sampleLength,pow_succ 2 n]
  constructor
  · rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  · calc
      _ ≤ 2 * (p^(c+2) * 2) * (p^(c+2) + p^(c+2)) := Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hh)) (by have := h.two_le; omega)
      _ = (p^(c+2))^2 * 2^3 := by ring
      _ ≤ (p^(c+2))^2 * p^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.two_le _)
      _ = _ := by rw [← pow_mul,← pow_add,mul_comm 2 (c+2)]

theorem exists_sample_valuation_cap (P : ℤ[X]) (c : ℕ) (hc : 6 ≤ c) :
    ∃ D : ℕ, ∀ (n p k : ℕ), p.Prime → p ∈ momentWindow c n → k < sampleLength c n →
      (P.eval (k:ℤ)).natAbs.factorization p ≤ D := by
  obtain ⟨d,hd⟩ := eval_natAbs_power P
  refine ⟨(2*(c+2)+3)*d,fun n p k h hp hk => ?_⟩
  obtain ⟨hl,hu⟩ := sampleLength_bounds hc h hp
  have ht : 2 ≤ sampleLength c n := (by nlinarith [h.two_le] : 2 ≤ p^2).trans hl
  by_cases hz : (P.eval (k:ℤ)).natAbs = 0
  · simp [hz]
  apply (Nat.pow_le_pow_iff_right h.one_lt).mp
  rw [pow_mul]
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) ((h.pow_dvd_iff_le_factorization hz).mpr le_rfl)).trans
    ((hd _ ht k (by simpa using hk.le)).trans (Nat.pow_le_pow_left hu _))

end FormalDerivativeRiemann.Dedekind
