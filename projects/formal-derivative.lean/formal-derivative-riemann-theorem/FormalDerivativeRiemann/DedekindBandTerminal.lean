import FormalDerivativeRiemann.DedekindBandBackward

/-! A large upward excursion ending at n survives across a product of endpoint intervals. Its contrapositive controls every suffix of the last half. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem primeBand_terminal_bound {a : ℝ} (ha : a ≤ 1)
    (h : ¬ bandSurplus (primeBandError K) a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n → ∀ i : ℕ, n/2 ≤ i → i ≤ n →
      primeBandError K n - primeBandError K i ≤ D * (n:ℝ)^(a-1) := by
  by_contra! hf
  apply h
  intro C hC N
  obtain ⟨n,hN,hn,i,hi,hi',he⟩ := hf (C+2) (by linarith) N
  have hb := bandRadius_le hn ha
  have ht : i < n := by
    apply lt_of_le_of_ne hi'
    intro hh
    rw [hh,sub_self] at he
    exact he.not_ge (by positivity)
  refine ⟨n,i-bandRadius n a,n,hN,hn,by omega,by omega,by omega,?_⟩
  intro u hu v hv
  obtain ⟨hu₁,hu₂⟩ := mem_Icc.mp hu
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hv
  have hl := primeBand_shift K (a := a) hn (by omega : n ≤ 6*u) (by omega : u ≤ i) (by omega)
  have hr := primeBand_shift K (a := a) hn (by omega : n ≤ 6*n) hv₁ (by omega)
  linarith only [he,hl,hr]

theorem splitResidual_dyadic_upper {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (h : ¬ bandSurplus (primeBandError K) a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n →
      splitResidual K n - splitResidual K (n/2) ≤ D * (n:ℝ)^a := by
  obtain ⟨D,hD,N,hN⟩ := primeBand_terminal_bound K ha' h
  have hl := bandLoss_pos K
  refine ⟨D + bandLoss K,by positivity,N,?_⟩
  intro n hn hn₂
  have he := primeBand_recover_upper K (by omega : 0 < n/2) (by omega : n/2 ≤ n)
    (by omega) (hN n hn hn₂)
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have heq : (n:ℝ) * (D * (n:ℝ)^(a-1)) = D * (n:ℝ)^a := by
    rw [Real.rpow_sub_one (zero_lt_one.trans_le hp).ne']
    field_simp
  rw [heq] at he
  rw [add_mul]
  exact he.trans (add_le_add le_rfl (le_mul_of_one_le_right hl.le (Real.one_le_rpow hp ha)))

end FormalDerivativeRiemann.Dedekind
