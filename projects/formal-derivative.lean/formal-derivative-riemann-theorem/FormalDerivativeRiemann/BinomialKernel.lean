import FormalDerivativeRiemann.FactorialPrimeReadout

/-!
# 中心二项式读数：奇端点、真实素幂与共同零点
-/

namespace FormalDerivativeRiemann.ClassicalZeta

open Complex Filter Topology Asymptotics MeasureTheory Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt
set_option autoImplicit false
set_option maxHeartbeats 1200000


def binomialMass (n : ℕ) : ℕ :=
  (if Even n then 1 else n/2+1) * n.choose (n/2)

theorem binomialMass_factorial (n : ℕ) :
    binomialMass n * (n/2).factorial * (n/2).factorial = n.factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n/2 ≤ n by omega)
  unfold binomialMass
  split
  · rename_i he
    rw [Nat.even_iff] at he
    rw [show n-n/2 = n/2 by omega] at h
    rwa [one_mul]
  · rename_i he
    rw [Nat.even_iff] at he
    rw [show n-n/2 = n/2+1 by omega, Nat.factorial_succ] at h
    rw [← h]
    ring

theorem intervalProduct_dvd_binomialMass (n : ℕ) :
    intervalProduct n ∣ binomialMass n := by
  unfold binomialMass
  split
  · rename_i he
    rw [one_mul]
    rw [Nat.even_iff] at he
    apply Finset.prod_primes_dvd _ (fun _ hp => (mem_filter.mp hp).2.prime)
    intro p hp
    obtain ⟨hp', hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hp'
    have hv := hprime.dvd_choose_add (show n/2 < p by omega)
      (show n-n/2 < p by omega) (by omega)
    rwa [show n/2+(n-n/2) = n by omega] at hv
  · exact intervalProduct_dvd_corrected_choose n

noncomputable def binomialKernel (x : ℝ) : ℂ :=
  floorCount x - 2 * floorCount (x/2)

theorem binomialKernel_eq (x : ℝ) :
    binomialKernel x = floorBlend ![1,-2] ![1,1/2] x := by
  simp [binomialKernel, floorBlend, Fin.sum_univ_two, sub_eq_add_neg, div_eq_inv_mul]

theorem binomialKernel_zero {ρ : ℂ} (hr : 0 < ρ.re) (hz : riemannZeta ρ = 0) :
    MellinConvergent binomialKernel (-ρ) ∧ mellin binomialKernel (-ρ) = 0 := by
  have hb : ∀ i : Fin 2, 0 < (![1,1/2] : Fin 2 → ℝ) i ∧
      (![1,1/2] : Fin 2 → ℝ) i ≤ 1 := by intro i; fin_cases i <;> norm_num
  have hc : (∑ i : Fin 2, (![1,-2] : Fin 2 → ℂ) i * ((![1,1/2] : Fin 2 → ℝ) i : ℂ)) = 0 := by
    norm_num [Fin.sum_univ_two]
  rw [funext binomialKernel_eq]
  exact ⟨floorBlend_convergent hb hc hr, floorBlend_vanishes_at_zero hb hc hr hz⟩

theorem binomialMass_prime_readout (n : ℕ) :
    (Real.log (binomialMass n : ℝ) : ℂ) = ∑ d ∈ Icc 1 n,
      (ArithmeticFunction.vonMangoldt d : ℂ) * binomialKernel (n / (d : ℝ)) := by
  have hp : binomialMass n ≠ 0 := by
    intro he
    have hh := binomialMass_factorial n
    rw [he, zero_mul, zero_mul] at hh
    exact Nat.factorial_ne_zero _ hh.symm
  have h := floorBlend_prime_readout (![1,-2] : Fin 2 → ℂ) (![1,1/2] : Fin 2 → ℝ)
    (by intro i; fin_cases i <;> norm_num) n
  have hn : ⌊(1/2 : ℝ)*n⌋₊ = n/2 := by
    rw [show (1/2 : ℝ)*n = n/(2:ℝ) by ring]
    simpa using Nat.floor_div_natCast (n : ℝ) 2
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
    Nat.floor_natCast, hn] at h
  simp_rw [binomialKernel_eq]
  rw [← h, ← binomialMass_factorial n, Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  push_cast
  ring

end FormalDerivativeRiemann.ClassicalZeta
