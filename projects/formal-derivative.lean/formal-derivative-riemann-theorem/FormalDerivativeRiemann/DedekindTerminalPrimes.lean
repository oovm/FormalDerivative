import FormalDerivativeRiemann.DedekindLargePrimeMean

/-! The last dyadic prime block has only the unit cofactor.
Its positive contribution is measured by the degree-one prime theorem. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset Complex Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (K : Type*) [Field K] [NumberField K]

def terminalPrimes (N : ℕ) := Nat.primesLE N \ Nat.primesLE (N/2)

theorem terminalPrime_mem {N p : ℕ} :
    p ∈ terminalPrimes N ↔ p.Prime ∧ N/2 < p ∧ p ≤ N := by
  rw [terminalPrimes,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,lt_of_not_ge fun he => h.2 ⟨he,h.1.2⟩,h.1.1⟩,
    fun h => ⟨⟨h.2.2,h.1⟩,fun he => h.2.1.not_ge he.1⟩⟩

theorem terminalPrime_cofactor {N p : ℕ} (hp : p ∈ terminalPrimes N) :
    N.sqrt < p ∧ N/p = 1 := by
  obtain ⟨h,hlo,hhi⟩ := terminalPrime_mem.mp hp
  have hn : N < 2*p := by omega
  have hsq : N < p*p := hn.trans_le (Nat.mul_le_mul_right _ h.two_le)
  have hs : N.sqrt < p := lt_of_not_ge fun hle => hsq.not_ge (Nat.le_sqrt.mp hle)
  refine ⟨hs,le_antisymm ?_ ((Nat.le_div_iff_mul_le h.pos).mpr (by simpa using hhi))⟩
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h.pos).mpr hn)

noncomputable def terminalMass (N : ℕ) : ℝ :=
  ∑ p ∈ terminalPrimes N, ‖normCount K p‖

theorem terminalMass_signed (N : ℕ) :
    ∑ p ∈ terminalPrimes N, normCount K p * inversePartial K (N/p) =
      (terminalMass K N : ℂ) := by
  rw [terminalMass,ofReal_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [(terminalPrime_cofactor hp).2,normCount_real]
  simp [inversePartial,normInverse_one]

theorem terminalMass_log (N : ℕ) :
    splitTheta K N - splitTheta K (N/2) =
      ∑ p ∈ terminalPrimes N, Real.log p * ‖normCount K p‖ := by
  have hsub : Nat.primesLE (N/2) ⊆ Nat.primesLE N := by
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.div_le_self _ _),hpr⟩
  rw [splitTheta,splitTheta,← sum_sdiff_eq_sub hsub]
  refine sum_congr rfl fun p hp => ?_
  have h := (terminalPrime_mem.mp hp).1
  rw [prime_count_log K h,normMangoldt_at_prime K h]
  rfl

end FormalDerivativeRiemann.Dedekind
