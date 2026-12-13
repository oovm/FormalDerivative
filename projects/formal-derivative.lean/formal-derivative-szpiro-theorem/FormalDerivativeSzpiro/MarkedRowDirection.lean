import FormalDerivativeSzpiro.MarkedRowVanish

/-! It suffices for the local columns to span one fixed direction.
The coefficients expressing it may change from node to node. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {K I J A : Type*} [Field K] [Fintype I] [Fintype J] [Fintype A]
variable {d m : ℕ}

theorem row_direction_survives {P : I → K[X]} (hP : ∀ i, (P i).natDegree ≤ d)
    {z : J → K} (hz : Function.Injective z) (hn : d < Fintype.card J * m)
    (u : J → A → I → K) (v : I → K) (t : K)
    (ht : ∑ i, v i * eval t (P i) = 1)
    (hs : ∀ j, ∃ b : A → K, ∀ i, v i = ∑ a, b a * u j a i) :
    ∃ j a, ¬ (X-C (z j))^m ∣ ∑ i, u j a i • P i := by
  by_contra! h
  let F := ∑ i, v i • P i
  have hF : F ≠ 0 := by
    have he : eval t F = 1 := by simpa only [F,eval_finsetSum,eval_smul,smul_eq_mul] using ht
    intro h0
    rw [h0,eval_zero] at he
    exact zero_ne_one he
  have hdeg : F.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_smul_le _ _).trans (hP i)
  have hd : contactPoly z (fun _ => m) ∣ F := by
    unfold contactPoly
    refine Fintype.prod_dvd_of_coprime ?_ ?_
    · intro i j hij
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hz.ne hij)).isUnit).pow
    intro j
    obtain ⟨b,hb⟩ := hs j
    have he : F = ∑ a, b a • (∑ i, u j a i • P i) := by
      simp only [F,hb,Finset.sum_smul,Finset.smul_sum,mul_smul]
      exact Finset.sum_comm
    rw [he]
    apply Finset.dvd_sum
    intro a _
    rw [smul_eq_C_mul]
    exact dvd_mul_of_dvd_right (h j a) _
  obtain ⟨hm,he⟩ := contact_degree z (fun _ => m)
  have hle := (hm.natDegree_le_of_dvd hF hd).trans hdeg
  rw [he,Finset.sum_const,Finset.card_univ,smul_eq_mul] at hle
  exact hn.not_ge hle

end FormalDerivative.Szpiro.FieldProfile.Line
