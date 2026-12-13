import FormalDerivativeRiemann.DedekindLargePrimeCost

/-! A uniform estimate over all selections of large prime blocks.
Absolute values are taken after cancellation within each cofactor row. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField ArithmeticFunction Finset Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem inversePartial_allowance {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ‖inversePartial K m‖ ≤
      a * (∑ j ∈ Icc 1 m, ‖normCount K j‖) + C := by
  have h := (inversePartial_mean K).norm.sub ((normCount_mean K).const_mul a)
  rw [norm_zero,zero_sub] at h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.eventually
    (gt_mem_nhds (neg_lt_zero.mpr (mul_pos ha (dedekindZeta_residue_pos K)))))
  let C := ∑ j ∈ range (M+1), ‖inversePartial K j‖
  have hc : 0 ≤ C := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C+1,by positivity,fun m => ?_⟩
  by_cases hm : M+1 ≤ m
  · have h' := hM m (by omega)
    simp only [norm_div,Complex.norm_natCast,← mul_div_assoc,← sub_div] at h'
    have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have he := (div_lt_iff₀ hp).mp h'
    linarith only [he,hc]
  · have hs : ‖inversePartial K m‖ ≤ C := single_le_sum (f := fun i => ‖inversePartial K i‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (lt_of_not_ge hm))
    exact hs.trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_add_of_nonneg_left (mul_nonneg ha.le (sum_nonneg fun _ _ => norm_nonneg _))))

theorem largePrime_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ N.sqrt < p ∧ p ≤ N) →
      ∑ p ∈ P, ‖normCount K p * inversePartial K (N/p)‖ ≤ ε * N := by
  let b := dedekindZeta_residue K + 1
  have hb : 0 < b := add_pos (dedekindZeta_residue_pos K) one_pos
  let a := (ε/2)/b
  have ha : 0 < a := div_pos (half_pos he) hb
  obtain ⟨C,hc,hC⟩ := inversePartial_allowance K ha
  filter_upwards [largePrime_cost K (div_pos (half_pos he) hc),
    (normCount_mean K).eventually (gt_mem_nhds (show dedekindZeta_residue K < b by
      unfold b; linarith)),eventually_ge_atTop 1] with N hp hN h1
  intro P hP
  let S := fun m => ∑ j ∈ Icc 1 m, ‖normCount K j‖
  have ht : S N ≤ b * N :=
    ((div_lt_iff₀ (by exact_mod_cast (show 0 < N from h1) : (0:ℝ) < N)).mp hN).le
  have hmass := (largePrime_mass K (N := N) (P := P)
    (fun p h => ⟨(hP p h).1,(hP p h).2.1⟩)).trans ht
  calc
    _ ≤ ∑ p ∈ P, (a * (‖normCount K p‖ * S (N/p)) + C * ‖normCount K p‖) := by
      refine sum_le_sum fun p _ => ?_
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (hC (N/p)) (norm_nonneg _)).trans ?_
      unfold S
      exact le_of_eq (by ring)
    _ ≤ a * (b * N) + C * (((ε/2)/C) * N) := by
      rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hmass ha.le)
        (mul_le_mul_of_nonneg_left (hp P hP) hc.le)
    _ = ε * N := by unfold a; field_simp; ring

end FormalDerivativeRiemann.Dedekind
