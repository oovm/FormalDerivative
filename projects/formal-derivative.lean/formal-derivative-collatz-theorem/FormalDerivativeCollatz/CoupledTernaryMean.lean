import FormalDerivativeCollatz.CoupledTernaryCriterion

namespace FormalDerivativeCollatz.Coupling

open Function Finset Filter Real
set_option autoImplicit false

/-- 每个三进余类最多取一个代表。按时限拆开后，同时控制全部最短到达时间。 -/
theorem front_mass_bound {b : ℕ} {A : Finset ℕ}
    (hi : Set.InjOn (fun z => z % 3^b) A) (hu : ∀ z ∈ A, z%3 ≠ 0) (s : ℕ) :
    ∑ z ∈ A, (1:ℝ) / 2^arrivalTime z b ≤
      3 * (3/2:ℝ)^s / 2^b + 3^b / 2^s := by
  have hcard : A.card ≤ 3^b := by
    have hsub : A.image (fun z => z % 3^b) ⊆ range (3^b) := by
      intro v hv
      obtain ⟨z, _, rfl⟩ := mem_image.mp hv
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    simpa only [card_image_of_injOn hi, card_range] using card_le_card hsub
  rw [← sum_filter_add_sum_filter_not A (fun z => arrivalTime z b ≤ s)]
  apply add_le_add
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^b), sum_mul]
    simpa only [div_mul_eq_mul_div, one_mul] using short_front_sum hi hu s
  · let L := A.filter fun z => ¬arrivalTime z b ≤ s
    have hc : L.card ≤ 3^b := (card_le_card (filter_subset _ _)).trans hcard
    calc
      _ ≤ ∑ _z ∈ L, (1:ℝ) / 2^s := by
        apply sum_le_sum
        intro z hz
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (le_of_not_ge (mem_filter.mp hz).2))
      _ = (L.card : ℝ) / 2^s := by simp [div_eq_mul_inv]
      _ ≤ _ := by gcongr; exact_mod_cast hc

/-- 以全部三进余类为分母，未选余类按零计。最优偏导的平均值呈指数衰减。 -/
theorem front_mean_decay {r : ℕ} {A : Finset ℕ}
    (hi : Set.InjOn (fun z => z % 3^(5*r)) A) (hu : ∀ z ∈ A, z%3 ≠ 0) :
    (∑ z ∈ A, (3:ℝ)^(5*r) / 2^arrivalTime z (5*r)) / 3^(5*r) ≤
      3 * (6561/8192:ℝ)^r + (243/256:ℝ)^r := by
  rw [sum_div]
  have he (k : ℕ) : (3:ℝ)^(5*r) / 2^k / 3^(5*r) = 1 / 2^k := by field_simp
  simp only [he]
  refine (front_mass_bound hi hu (8*r)).trans ?_
  rw [pow_mul, pow_mul, pow_mul, pow_mul, mul_div_assoc, ← div_pow, ← div_pow]
  norm_num

end FormalDerivativeCollatz.Coupling
