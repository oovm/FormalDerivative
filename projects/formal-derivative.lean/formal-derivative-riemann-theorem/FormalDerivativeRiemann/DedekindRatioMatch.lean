import FormalDerivativeRiemann.DedekindGroupedMass

/-!
# 不同范数之比落在有限集合时，每行每列的配对数都受该集合大小控制
-/

namespace FormalDerivativeRiemann.Dedekind

open Finset NumberField Complex Filter Topology Asymptotics MeasureTheory
open scoped Classical ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

def matchedRatio (S : Finset (ℕ × ℕ)) (m n : ℕ) : Prop :=
  ∃ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ m * p.2 = n * p.1

theorem ratio_row_card (S : Finset (ℕ × ℕ)) (N m : ℕ) :
    #((range N).filter (fun n => n ≠ m ∧ matchedRatio S m n)) ≤ #S := by
  refine (card_le_card (t := S.image (fun p => m * p.2 / p.1)) ?_).trans card_image_le
  intro n hn
  obtain ⟨p,hp,h1,_,he⟩ := (mem_filter.mp hn).2.2
  exact mem_image.mpr ⟨p,hp,by rw [he, Nat.mul_div_cancel _ h1]⟩

theorem ratio_col_card (S : Finset (ℕ × ℕ)) (N n : ℕ) :
    #((range N).filter (fun m => n ≠ m ∧ matchedRatio S m n)) ≤ #S := by
  refine (card_le_card (t := S.image (fun p => n * p.1 / p.2)) ?_).trans card_image_le
  intro m hm
  obtain ⟨p,hp,_,h2,he⟩ := (mem_filter.mp hm).2.2
  exact mem_image.mpr ⟨p,hp,by rw [← he, Nat.mul_div_cancel _ h2]⟩

/-- 正范数的比落在方盒中，只需约去最大公因数后两边都不超过 H。 -/
noncomputable def ratioBox (H : ℕ) : Finset (ℕ × ℕ) := Icc 1 H ×ˢ Icc 1 H

theorem ratioBox_card (H : ℕ) : #(ratioBox H) = H ^ 2 := by
  simp [ratioBox, sq]

theorem small_reduced_ratio {m n H : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hm' : m / m.gcd n ≤ H) (hn' : n / m.gcd n ≤ H) :
    matchedRatio (ratioBox H) m n := by
  have hg : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n hm
  have he : m / m.gcd n * m.gcd n = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hf : n / m.gcd n * m.gcd n = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have h1 : 0 < m / m.gcd n := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at he; omega
  have h2 : 0 < n / m.gcd n := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hf; omega
  refine ⟨(m / m.gcd n, n / m.gcd n), mem_product.mpr
    ⟨mem_Icc.mpr ⟨h1,hm'⟩,mem_Icc.mpr ⟨h2,hn'⟩⟩, h1, h2, ?_⟩
  apply Nat.eq_of_mul_eq_mul_right hg
  change m * (n / m.gcd n) * m.gcd n = n * (m / m.gcd n) * m.gcd n
  rw [mul_assoc, hf, mul_assoc, he, mul_comm]

end FormalDerivativeRiemann.Dedekind
