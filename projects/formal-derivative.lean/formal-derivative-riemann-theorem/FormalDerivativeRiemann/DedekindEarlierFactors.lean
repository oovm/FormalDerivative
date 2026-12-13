import FormalDerivativeRiemann.DedekindMangoldtInterval
import FormalDerivativeRiemann.DedekindInverseBound

/-! Dirichlet convolution on the same norm. Apart from the target term,
both the prime-power norm and the cofactor lie strictly to the left of
a log window of width at most log 2. The unit contributes zero. -/

namespace FormalDerivativeRiemann.Dedekind
open NumberField Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

def earlierFactors (n : ℕ) : Finset ℕ :=
  n.properDivisors.filter fun d => 1 < d

theorem earlierFactors_delay {n d : ℕ} (hd : d ∈ earlierFactors n) :
    1 < d ∧ 1 < n/d ∧ 2*d ≤ n ∧ 2*(n/d) ≤ n := by
  obtain ⟨hp,h⟩ := mem_filter.mp hd
  have hq := Nat.one_lt_div_of_mem_properDivisors hp
  have he := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hp).1
  exact ⟨h,hq,(Nat.mul_le_mul_right d hq).trans_eq ((mul_comm _ _).trans he),
    (Nat.mul_le_mul_right _ h).trans_eq he⟩

theorem earlierFactors_before {n d : ℕ} {b X : ℝ} (hb : b ≤ Real.log 2)
    (hn : n ∈ normInterval b X) (hd : d ∈ earlierFactors n) :
    Real.log d < X-b ∧ Real.log (n/d : ℕ) < X-b := by
  obtain ⟨hd',hq,hl,hr⟩ := earlierFactors_delay hd
  have h (i : ℕ) (hi : 1 < i) (hle : 2*i ≤ n) : Real.log i < X-b := by
    have hp : 0 < (i:ℝ) := by exact_mod_cast (by omega : 0 < i)
    have ht : Real.log (2*(i:ℝ)) < X :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hle : 2*(i:ℝ) ≤ n)).trans_lt
        (mem_normInterval.mp hn).2.2
    rw [Real.log_mul (by norm_num) hp.ne'] at ht
    linarith
  exact ⟨h d hd' hl,h _ hq hr⟩

variable (K : Type*) [Field K] [NumberField K]

noncomputable def earlierMass (n : ℕ) : ℝ :=
  ∑ d ∈ earlierFactors n, ‖normMangoldt K d‖ * ‖normCount K (n/d)‖

theorem normCount_log_split {n : ℕ} (hn : 1 ≤ n) :
    Real.log n * ‖normCount K n‖ = ‖normMangoldt K n‖ + earlierMass K n := by
  have h1 : ‖normMangoldt K 1‖ = 0 :=
    le_antisymm (by simpa using normMangoldt_le_vonMangoldt K 1) (norm_nonneg _)
  have hlog : ‖Complex.log n‖ = Real.log n := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg _),
      Complex.norm_real,Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hn))]
  rw [← hlog,normCount_log_eq,← Nat.insert_self_properDivisors (by omega : n ≠ 0),
    sum_insert Nat.self_notMem_properDivisors,Nat.div_self (by omega : 0 < n),
    normCount_one,norm_one,mul_one,earlierMass,earlierFactors,sum_filter]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  by_cases h : 1 < d
  · rw [ite_eq_left h]
  have hd' := Nat.pos_of_mem_properDivisors hd
  obtain rfl : d = 1 := by omega
  simp [h1]

noncomputable def idealLogMass (b X : ℝ) : ℝ :=
  ∑ n ∈ normInterval b X, Real.log n * ‖normCount K n‖ / n

noncomputable def earlierWindowMass (b X : ℝ) : ℝ :=
  ∑ n ∈ normInterval b X, earlierMass K n / n

theorem idealLogMass_split (b X : ℝ) :
    idealLogMass K b X = mangoldtSum K b X + earlierWindowMass K b X := by
  rw [idealLogMass,mangoldtSum,earlierWindowMass,← sum_add_distrib]
  exact sum_congr rfl fun n hn => by rw [normCount_log_split K (mem_normInterval.mp hn).1,add_div]

end FormalDerivativeRiemann.Dedekind
