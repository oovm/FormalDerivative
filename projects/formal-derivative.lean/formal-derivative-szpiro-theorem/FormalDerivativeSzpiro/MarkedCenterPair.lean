import FormalDerivativeSzpiro.MarkedCenterBlock

/-! The two-column obstruction does not need even one positive
derivative of the target normalization. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n d m : ℕ} {z x y : Fin n → 𝓞 K}

theorem center_pair_no (hn : 2 ≤ n) (hd : 2*d ≤ n*m)
    (hz : Function.Injective z) (hx : ∀ j, (x j : K) ≠ 0)
    (hr : Function.Injective (fun j => (y j : K)/(x j : K))) (t : Fin n) :
    ¬ centerRow (algebraMap (𝓞 K) K) d (m+1) z
      (fun j => ![x j,-y j]) (z t) ![0,y t] := by
  rintro ⟨P,hP,hu,hv⟩
  have ht : (y t : K) * eval (z t : K) (P 1) = 1 := by
    simpa [Fin.sum_univ_two] using hv
  have hb := right_ne_zero_of_mul (ht.trans_ne one_ne_zero)
  have hzi : Function.Injective (fun j => (z j : K)) :=
    (IsFractionRing.injective (𝓞 K) K).comp hz
  have he (j) : (X-C (z j : K))^(m+1) ∣
      P 0 - C ((y j : K)/(x j : K)) * P 1 := by
    refine jet_ratio_contact (hx j) ((jet_difference_iff _ _ _ _ _ _).mp ?_)
    have h := hu j
    rw [Fin.sum_univ_two] at h
    change (X-C (z j : K))^(m+1) ∣ (x j : K) • P 0 +
      (algebraMap (𝓞 K) K) (-y j) • P 1 at h
    rw [map_neg,neg_smul,← sub_eq_add_neg,smul_eq_C_mul,smul_eq_C_mul] at h
    exact h
  rcases matching_budget (m := fun _ => m+1) hzi hr he t (Nat.succ_pos _) hb with hw|hf
  · simp only [Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hw
    have h := hw.trans_le (Nat.add_le_add (hP 0) (hP 1))
    omega
  · rw [← sum_erase_add _ _ (mem_univ t)] at hf
    have hflat : (n-1)*(m+1) ≤ d := by
      have heq : (n-1)*(m+1) = ∑ _i ∈ univ.erase t, (m+1) := by
        rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin]
      rw [heq]
      refine le_trans ?_ (hf.trans (hP 1))
      refine le_trans (sum_le_sum ?_) (Nat.le_add_right _ _)
      intro i hi
      simp [(mem_erase.mp hi).1]
    have hc := Nat.mul_le_mul_right m (show n ≤ 2*(n-1) by omega)
    rw [Nat.mul_add,Nat.mul_one] at hflat
    rw [Nat.mul_assoc] at hc
    omega

end FormalDerivative.Szpiro.FieldProfile.Line
