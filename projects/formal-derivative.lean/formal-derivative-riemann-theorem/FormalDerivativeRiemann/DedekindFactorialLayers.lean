import FormalDerivativeRiemann.DedekindSimpleDigit

/-!
# 每个简单根在阶乘的每个素幂层至少贡献一次完整周期
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem residueRootCount_lift_le {P : ℤ[X]} {p e : ℕ} (hp : p.Prime)
    (hs : SimpleValuePrime P p) (he : 0 < e) :
    residueRootCount P (p^e) ≤ residueRootCount P (p^(e+1)) := by
  rw [← valueHits_period P (pow_pos hp.pos e),← valueHits_period P (pow_pos hp.pos (e+1))]
  unfold valueHits
  rw [← card_filter,← card_filter]
  let S := (range (p^e)).filter fun k : ℕ => ((p^e:ℕ):ℤ) ∣ P.eval (k:ℤ)
  let T := (range (p^(e+1))).filter fun k : ℕ => ((p^(e+1):ℕ):ℤ) ∣ P.eval (k:ℤ)
  have h : S ⊆ T.image (fun k => k % p^e) := by
    intro k hk
    obtain ⟨hk,h⟩ := mem_filter.mp hk
    obtain ⟨y,hy,hd,hr⟩ := exists_simple_lift hp hs he (mem_range.mp hk) h
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr hy,hd⟩,hr⟩
  exact (card_le_card h).trans card_image_le

theorem residueRootCount_le_power {P : ℤ[X]} {p e : ℕ} (hp : p.Prime)
    (hs : SimpleValuePrime P p) (he : 1 ≤ e) :
    residueRootCount P p ≤ residueRootCount P (p^e) := by
  induction e, he using Nat.le_induction with
  | base => simp
  | succ e he ih => exact ih.trans (residueRootCount_lift_le hp hs he)

theorem factorial_layers_le {P : ℤ[X]} {p : ℕ} (hp : p.Prime) (hs : SimpleValuePrime P p)
    (N : ℕ) :
    residueRootCount P p * N.factorial.factorization p ≤
      ∑ e ∈ Ico 1 (Nat.log p N + 1), valueHits P (p^e) N := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self _), Finset.mul_sum]
  apply sum_le_sum
  intro e he
  rw [valueHits_split P (pow_pos hp.pos e),mul_comm (residueRootCount P p)]
  exact (Nat.mul_le_mul_left _ (residueRootCount_le_power hp hs (mem_Ico.mp he).1)).trans
    (Nat.le_add_right _ _)

end FormalDerivativeRiemann.Dedekind
