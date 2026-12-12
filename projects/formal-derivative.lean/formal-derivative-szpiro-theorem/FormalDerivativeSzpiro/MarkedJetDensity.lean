import FormalDerivativeSzpiro.MarkedFreeBatch

/-! Uniform exclusion at every target. After removing the common
Frobenius factor, each of the n nodes still contributes m derivatives. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n d m : ℕ} {z x y : Fin n → 𝓞 K}

theorem dense_jet_cutoff (hn : 2 ≤ n) (hd : 2*d ≤ n*m)
    (hz : Function.Injective z) (hx : ∀ j, (x j : K) ≠ 0)
    (hr : Function.Injective (fun j => (y j : K)/(x j : K))) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p), N < p →
      ∀ (t : Fin n) (s D : ℕ), D < (d+1)*p^s →
        ¬ pairJets f D z x y (fun _ => (m+1)*p^s) t := by
  have ht (t : Fin n) : ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : 𝓞 K →+* ZMod p),
      N < p → ¬ pairJets f d z x y (fun _ => m+1) t := by
    by_contra! h
    rcases jet_matching_budget (d := d) (m := fun _ => m+1) (t := t)
      hz hx hr (Nat.succ_pos m) h with hw|hf
    · simp only [Nat.add_sub_cancel,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hw
      exact hw.not_ge hd
    · rw [← sum_erase_add _ _ (mem_univ t)] at hf
      have hflat : (n-1)*(m+1) ≤ d := by
        have he : (n-1)*(m+1) = ∑ _i ∈ univ.erase t, (m+1) := by
          rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ t),card_univ,Fintype.card_fin]
        rw [he]
        refine le_trans ?_ hf
        refine le_trans (sum_le_sum ?_) (Nat.le_add_right _ _)
        intro i hi
        simp [(mem_erase.mp hi).1]
      have hn' : n ≤ 2*(n-1) := by omega
      have hc := Nat.mul_le_mul_right m hn'
      rw [Nat.mul_add, Nat.mul_one] at hflat
      rw [Nat.mul_assoc] at hc
      omega
  choose N hN using ht
  refine ⟨univ.sup N,fun p hp f hbig t s D hD h => ?_⟩
  exact hN t p f ((le_sup (f := N) (mem_univ t)).trans_lt hbig)
    (pair_jet_contract (m := fun _ => m+1) hD h)

end FormalDerivative.Szpiro.FieldProfile.Line
