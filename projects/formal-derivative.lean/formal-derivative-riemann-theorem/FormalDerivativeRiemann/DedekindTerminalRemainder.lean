import FormalDerivativeRiemann.DedekindTerminalLower

/-! Remove the terminal primes from the actual truncated convolution,
without discarding any composite norms or the moving cutoff. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField ArithmeticFunction Finset Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (K : Type*) [Field K] [NumberField K]

noncomputable def terminalRemainder (N : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 N \ terminalPrimes N,
    (inversePrefix K N.sqrt * (inversePrefix K N.sqrt * normCount K)) k

theorem terminal_decomposition (N : ℕ) :
    inverseBilinear K N = (terminalMass K N : ℂ) + terminalRemainder K N := by
  let F := inversePrefix K N.sqrt * (inversePrefix K N.sqrt * normCount K)
  have hsub : terminalPrimes N ⊆ Icc 1 N := fun _ hp =>
    mem_Icc.mpr ⟨(terminalPrime_mem.mp hp).1.pos,(terminalPrime_mem.mp hp).2.2⟩
  have hh : ∑ p ∈ terminalPrimes N, F p = (terminalMass K N : ℂ) := by
    rw [← terminalMass_signed]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hcut,he⟩ := terminalPrime_cofactor hp
    have hl := largePrime_short hcut
    rw [he] at hl ⊢
    simpa only [mul_one,inversePartial,Icc_self,sum_singleton] using
      outer_prime_survivor K (terminalPrime_mem.mp hp).1 hcut hl
  have hu : ∑ n ∈ Icc 1 N, inversePrefix K N.sqrt n = inversePartial K N.sqrt := by
    simpa only [mul_one,inversePartial] using inversePrefix_sum K (Nat.sqrt_le_self N) (fun _ => 1)
  have hs : inversePartial K N = 2 * inversePartial K N.sqrt - ∑ k ∈ Icc 1 N, F k := by
    unfold inversePartial
    rw [sum_congr rfl (fun n (hn : n ∈ Icc 1 N) => inversePrefix_reconstruct K
      ((mem_Icc.mp hn).2.trans_lt (Nat.lt_succ_sqrt' N))),sum_sub_distrib,← Finset.mul_sum,hu]
    rfl
  rw [← hh,terminalRemainder,add_comm,sum_sdiff hsub]
  exact sub_right_inj.mp ((inversePartial_sqrt K N).symm.trans hs)

theorem terminal_row_lower {a : ℝ} (ha : a < 1) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C * (N:ℝ)^a <
      ∑ p ∈ terminalPrimes N, ‖normCount K p * inversePartial K (N/p)‖ := by
  filter_upwards [terminalMass_exceeds K ha C] with N hn
  apply hn.trans_le
  apply le_of_eq
  exact sum_congr rfl fun p hp => by
    rw [(terminalPrime_cofactor hp).2]
    simp [inversePartial,normInverse_one]

end FormalDerivativeRiemann.Dedekind
