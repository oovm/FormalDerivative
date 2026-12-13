import FormalDerivativeRiemann.DedekindBandSurplus

/-! Recover a one-sided bound for every suffix from the nonnegative complementary multiplicities. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Complex Filter Topology Finset ArithmeticFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem complementBand_shift {a : ℝ} {n i j : ℕ} (hn : 2 ≤ n) (hi : n ≤ 6*i)
    (hij : i ≤ j) (hl : j ≤ i + 2*bandRadius n a) :
    complementBand K i - complementBand K j ≤ (Module.finrank ℚ K:ℝ) * (n:ℝ)^(a-1) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hip : 0 < i := by omega
  have hrad : (bandRadius n a : ℝ) ≤ (n:ℝ)^a/12 := Nat.floor_le (by positivity)
  have hl' : (j:ℝ) ≤ i + 2*(bandRadius n a:ℝ) := by exact_mod_cast hl
  have hi' : (n:ℝ) ≤ 6*i := by exact_mod_cast hi
  have hpj : 0 < (j:ℝ) := Nat.cast_pos.mpr (hip.trans_le hij)
  have hlp := Real.log_nonneg (show (1:ℝ) ≤ (j:ℝ)/i from
    (one_le_div (by positivity : (0:ℝ) < i)).mpr (by exact_mod_cast hij))
  have hw : 0 ≤ ∑ p ∈ Nat.primesLE j \ Nat.primesLE i,
      ((Module.finrank ℚ K - linearMultiplicity K p : ℕ) : ℝ) *
        Real.log p * ((p:ℝ)-1)/(p:ℝ)^2 := by
    refine sum_nonneg fun p h => ?_
    have hpr := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h).1).2
    have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hpr.one_le
    have h2 := Real.log_nonneg h1
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h1)) (sq_nonneg _)
  refine le_trans (b := (Module.finrank ℚ K:ℝ) * Real.log ((j:ℝ)/i)) ?_ ?_
  · linarith only [complementBand_formula K hip hij,hw,hlp]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (Real.log_le_sub_one_of_pos (div_pos hpj (by positivity : (0:ℝ) < i))).trans ?_
  rw [show (j:ℝ)/i-1 = ((j:ℝ)-i)/i by rw [sub_div,div_self (by positivity : (i:ℝ) ≠ 0)]]
  rw [Real.rpow_sub_one hp.ne',div_le_div_iff₀ (by positivity) hp]
  linarith only [mul_le_mul_of_nonneg_right hl' hp.le,mul_le_mul_of_nonneg_right hrad hp.le,
    mul_le_mul_of_nonneg_left hi' (Real.rpow_nonneg hp.le a)]

theorem complementBand_terminal_bound {a : ℝ} (ha : a ≤ 1)
    (h : ¬ bandSurplus (complementBand K) a) :
    ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ n ≥ N, 2 ≤ n → ∀ i : ℕ, n/2 ≤ i → i ≤ n →
      complementBand K n - complementBand K i ≤ D * (n:ℝ)^(a-1) := by
  by_contra! hf
  apply h
  intro C hC N
  obtain ⟨n,hN,hn,i,hi,hi',he⟩ := hf (C+2*(Module.finrank ℚ K:ℝ)) (by positivity) N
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
  have hl := complementBand_shift K (a := a) hn (by omega : n ≤ 6*u) (by omega : u ≤ i) (by omega)
  have hr := complementBand_shift K (a := a) hn (by omega : n ≤ 6*n) hv₁ (by omega)
  linarith only [he,hl,hr]

end FormalDerivativeRiemann.Dedekind
