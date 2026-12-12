import FormalDerivativeSzpiro.MarkedFreePair

/-! A polynomial identity can be forced without setting any of the
non-target outputs to zero. The varying values are the actual ratios. -/
namespace FormalDerivative.Szpiro.FieldProfile.Line
open Polynomial
open scoped Classical

variable {K A J : Type*} [Field K] [CommRing A] [Fintype J] {f : A →+* K}
variable {z x y : J → A} {t : J} {T d : ℕ} {b : K}

theorem free_pair_bound (hb : b ≠ 0) (hz : Function.Injective (fun j => f (z j)))
    (hx : ∀ j, f (x j) ≠ 0)
    (hr : ∀ j, f (x j) * (b - f (z j))^T = f (y j) * f (z j)^T)
    (h : pairJets f d z x y (fun _ => 1) t) :
    Fintype.card J ≤ T+d ∨ T ≤ d := by
  obtain ⟨P,Q,hP,hQ,he,ht⟩ := pair_value_iff.mp h
  let F : K[X] := X^T * P - (C b-X)^T * Q
  have hvan (j : J) : eval (f (z j)) F = 0 := by
    simp only [F, eval_sub, eval_mul, eval_pow, eval_X, eval_C, sub_eq_zero]
    apply mul_left_cancel₀ (hx j)
    rw [mul_left_comm, he j, ← mul_assoc (f (x j)), hr j]
    ring
  by_cases hF : F = 0
  · right
    have hcop : IsCoprime (X : K[X]) (C b - X) := by
      refine ⟨C b⁻¹, C b⁻¹, ?_⟩
      rw [← mul_add, add_sub_cancel, ← map_mul, inv_mul_cancel₀ hb, map_one]
    have hd : (X : K[X])^T ∣ (C b-X)^T * Q :=
      ⟨P, (sub_eq_zero.mp hF).symm⟩
    have hne : Q ≠ 0 := fun h0 => by simp [h0] at ht
    have hl := (monic_X.pow T).natDegree_le_of_dvd hne (hcop.pow.dvd_of_dvd_mul_left hd)
    rw [natDegree_X_pow] at hl
    exact hl.trans hQ
  · left
    have hdeg : F.natDegree ≤ T+d := by
      apply (natDegree_sub_le _ _).trans
      have hlin : (C b - X).natDegree = 1 := by rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]
      refine max_le ((natDegree_mul_le ..).trans (Nat.add_le_add (natDegree_X_pow_le T) hP))
        ((natDegree_mul_le ..).trans (Nat.add_le_add ?_ hQ))
      rw [natDegree_pow, hlin, mul_one]
    have hl := (contact_budget_iff (y := fun j => f (z j))
      (fun i j hij => (sub_ne_zero.mpr (hz.ne hij)).isUnit) (fun _ => 1) (T+d)).mp
      ⟨F,hF,hdeg,fun j k hk => by rw [Nat.lt_one_iff.mp hk,hasseDeriv_zero',hvan]⟩
    simpa using hl

theorem free_pair_exact (hb : b ≠ 0) (hz : Function.Injective (fun j => f (z j)))
    (hx : ∀ j, f (x j) ≠ 0) (ht : f (y t) * f (z t)^T ≠ 0)
    (hr : ∀ j, f (x j) * (b - f (z j))^T = f (y j) * f (z j)^T)
    (hn : 2*T ≤ Fintype.card J) :
    pairJets f d z x y (fun _ => 1) t ↔ T ≤ d := by
  refine ⟨fun h => ?_, fun hd => free_pair_upper hd ht hr⟩
  have := free_pair_bound hb hz hx hr h
  omega

end FormalDerivative.Szpiro.FieldProfile.Line
