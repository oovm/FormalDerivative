import FormalDerivativeRiemann.DedekindBilinearMass

/-! A prime outside the cofactor occurs on exactly one side of a
norm factorization. Keep its position until the signed sum is formed. -/
namespace FormalDerivativeRiemann.Dedekind
open Finset ArithmeticFunction
set_option autoImplicit false

theorem split_prime_fiber {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m)
    (F : ℕ → ℕ → ℂ) :
    ∑ x ∈ (p*m).divisorsAntidiagonal, F x.1 x.2 =
      (∑ x ∈ m.divisorsAntidiagonal, F (p*x.1) x.2) +
      ∑ x ∈ m.divisorsAntidiagonal, F x.1 (p*x.2) := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have hpm := mul_ne_zero hp.ne_zero hm0
  rw [← sum_filter_add_sum_filter_not _ (fun x : ℕ × ℕ => p ∣ x.1)]
  symm
  congr 1
  · refine sum_bij (fun x _ => (p*x.1,x.2)) ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨i,j⟩ hij
      have h : i*j = m := (Nat.mem_divisorsAntidiagonal.mp hij).1
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨by change p*i*j = p*m; rw [mul_assoc,h],hpm⟩,dvd_mul_right _ _⟩
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨Nat.eq_of_mul_eq_mul_left hp.pos h.1,h.2⟩
    · rintro ⟨i,j⟩ hij
      obtain ⟨h,hd⟩ := mem_filter.mp hij
      obtain ⟨a,ha⟩ := (show p ∣ i from hd)
      subst i
      have he : p*a*j = p*m := (Nat.mem_divisorsAntidiagonal.mp h).1
      rw [mul_assoc] at he
      exact ⟨(a,j),Nat.mem_divisorsAntidiagonal.mpr
        ⟨Nat.eq_of_mul_eq_mul_left hp.pos he,hm0⟩,rfl⟩
  · refine sum_bij (fun x _ => (x.1,p*x.2)) ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨i,j⟩ hij
      have h : i*j = m := (Nat.mem_divisorsAntidiagonal.mp hij).1
      exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr
        ⟨by change i*(p*j) = p*m; rw [mul_left_comm,h],hpm⟩,
        fun hd => hm (h ▸ dvd_mul_of_dvd_left hd j)⟩
    · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ h
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.1,Nat.eq_of_mul_eq_mul_left hp.pos h.2⟩
    · rintro ⟨i,j⟩ hij
      obtain ⟨h,hd⟩ := mem_filter.mp hij
      have he : i*j = p*m := (Nat.mem_divisorsAntidiagonal.mp h).1
      obtain ⟨a,ha⟩ := (hp.dvd_mul.mp (show p ∣ i*j by rw [he]; exact dvd_mul_right _ _)).resolve_left hd
      subst j
      rw [mul_left_comm] at he
      exact ⟨(i,a),Nat.mem_divisorsAntidiagonal.mpr
        ⟨Nat.eq_of_mul_eq_mul_left hp.pos he,hm0⟩,rfl⟩

end FormalDerivativeRiemann.Dedekind
