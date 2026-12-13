import FormalDerivativeRiemann.DedekindSquareHits

/-!
# 以实际首次整除的加权和控制额外重数
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem extraHit_as_sum (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) :
    extraHit S w a = ∑ p ∈ S with p.Prime, ((a.natAbs.factorization p - 1 : ℕ):ℝ) * w p := by
  refine sum_subset ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
  · intro p hp hn
    have h : p ∉ a.natAbs.primeFactors := fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hp).1⟩)
    rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at h
    simp [h]

theorem extraCount_le {P : ℤ[X]} {p N D : ℕ} (hp : p.Prime) (hs : SimpleValuePrime P p)
    (hn : p^2 ≤ N) (hd : ∀ k < N, (P.eval (k:ℤ)).natAbs.factorization p ≤ D) :
    p * (∑ k ∈ range N, ((P.eval (k:ℤ)).natAbs.factorization p - 1)) ≤
      4 * D * valueHits P p N := by
  have he : (∑ k ∈ range N, ((P.eval (k:ℤ)).natAbs.factorization p - 1)) ≤
      D * valueHits P (p^2) N := by
    rw [valueHits,Finset.mul_sum]
    refine sum_le_sum fun k hk => ?_
    split
    · rw [mul_one]; exact (Nat.sub_le _ _).trans (hd k (mem_range.mp hk))
    · rename_i h
      rw [mul_zero]
      have hz : (P.eval (k:ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr
        (fun he => h (by rw [he]; exact dvd_zero _))
      have hf : ¬2 ≤ (P.eval (k:ℤ)).natAbs.factorization p := by
        intro ht
        apply h
        rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
        exact (hp.pow_dvd_iff_le_factorization hz).mpr ht
      omega
  calc
    _ ≤ p * (D * valueHits P (p^2) N) := Nat.mul_le_mul_left _ he
    _ = D * (p * valueHits P (p^2) N) := by ring
    _ ≤ D * (4 * valueHits P p N) := Nat.mul_le_mul_left _ (square_hits_le hp hs hn)
    _ = _ := by ring

theorem weighted_extra_le (P : ℤ[X]) (S : Finset ℕ) (N D : ℕ) (w : ℕ → ℝ) {R : ℝ}
    (h : ∀ p ∈ S, p.Prime → R ≤ p ∧ 0 ≤ w p ∧ SimpleValuePrime P p ∧
      p^2 ≤ N ∧ ∀ k < N, (P.eval (k:ℤ)).natAbs.factorization p ≤ D) :
    R * (∑ k ∈ range N, extraHit S w (P.eval (k:ℤ))) ≤
      4 * (D:ℝ) * blockHit P S w N 0 := by
  simp only [extraHit_as_sum,blockHit,zero_add,firstHit]
  rw [sum_comm,Finset.mul_sum]
  conv_rhs => rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hm,hh⟩ := mem_filter.mp hp
  obtain ⟨hr,hw,hs,hn,hd⟩ := h p hm hh
  have hb := extraCount_le hh hs hn hd
  have hc : (p:ℝ) * (∑ k ∈ range N, (((P.eval (k:ℤ)).natAbs.factorization p - 1 : ℕ):ℝ)) ≤
      4 * (D:ℝ) * (valueHits P p N:ℝ) := by exact_mod_cast hb
  have he : (∑ k ∈ range N, if (p:ℤ) ∣ P.eval (k:ℤ) then w p else 0) =
      (valueHits P p N:ℝ) * w p := by
    rw [valueHits,Nat.cast_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    split <;> simp
  rw [he,← Finset.sum_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hr (by positivity)).trans hc) hw

end FormalDerivativeRiemann.Dedekind
