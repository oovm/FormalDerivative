import FormalDerivativeCollatz.CoupledLateEarly

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem scaled_drop_time (p j b : ℕ) (hj : j ≤ 21*p)
    (S : Finset ℕ) (hs : S ⊆ range (b*2^(30*p))) (hlo : ∀ n ∈ S, 2^(30*p) ≤ n)
    (hhi : ∀ n ∈ S, shortcut^[j] n ≤ 2^(12*p)) : S.card ≤ b * 2^(19*p) := by
  have hj' : j ≤ 30*p := by omega
  have hi : 20^j ≤ 2^(25*p) * 9^j := by
    have ht := Nat.pow_le_pow_left early_drop_margin.le p
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul] at ht
    have hm : 20^j*20^(21*p-j) = 20^(21*p) := by rw [← pow_add,Nat.add_sub_of_le hj]
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 20^(21*p-j))
    rw [hm]
    calc
      _ ≤ 2^(25*p)*9^(21*p) := ht
      _ = 2^(25*p)*9^j*9^(21*p-j) := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hj]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have he : b*2^(30*p) = b*2^(30*p-j)*2^j := by
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel hj']
  rw [he] at hs
  have hc := early_drop_count S j _ _ _ hs hlo hhi
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 9^j*(2^(30*p))^2)
  refine hc.trans ?_
  calc
    _ = b * 2^(30*p) * 20^j * (2^(12*p))^2 := by
      rw [he,show 20^j = 2^j*10^j by rw [← mul_pow]; norm_num]
      ring
    _ ≤ b * 2^(30*p) * (2^(25*p)*9^j) * (2^(12*p))^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)
    _ = b * 9^j * 2^(30*p+25*p+12*p*2) := by rw [pow_add,pow_add,pow_mul]; ring
    _ = b * 9^j * 2^(19*p+30*p*2) := by rw [show 30*p+25*p+12*p*2 = 19*p+30*p*2 by omega]
    _ = _ := by rw [pow_add,pow_mul]; ring

open scoped Classical

noncomputable def earlySet (b p : ℕ) : Finset ℕ :=
  (Ico (2^(30*p)) (b*2^(30*p))).filter (fun n => ∃ j ∈ range (21*p+1),
    shortcut^[j] n ≤ 2^(12*p))

theorem earlySet_card (b p : ℕ) : (earlySet b p).card ≤ (21*p+1)*(b*2^(19*p)) := by
  let S := fun j => (Ico (2^(30*p)) (b*2^(30*p))).filter
    (fun n => shortcut^[j] n ≤ 2^(12*p))
  have hsub : earlySet b p ⊆ (range (21*p+1)).biUnion S := by
    intro n hn
    simp only [earlySet,mem_filter] at hn
    obtain ⟨hn,j,hj,ht⟩ := hn
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hn,ht⟩⟩
  refine (card_le_card hsub).trans ?_
  simpa only [card_range] using card_biUnion_le_card_mul (range (21*p+1)) S (b*2^(19*p))
    (fun j hj => scaled_drop_time p j b (Nat.le_of_lt_succ (mem_range.mp hj)) (S j)
      (fun _ hn => mem_range.mpr (mem_Ico.mp (mem_filter.mp hn).1).2)
      (fun _ hn => (mem_Ico.mp (mem_filter.mp hn).1).1) (fun _ hn => (mem_filter.mp hn).2))

end FormalDerivativeCollatz.Coupling
