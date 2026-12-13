import FormalDerivativeRiemann.DedekindValuationCriterion
import FormalDerivativeRiemann.DedekindValuePeriodShift

/-!
# 从一个正整数的素因数分解读出整个原始窗口
-/

namespace FormalDerivativeRiemann.Dedekind

open NumberField Polynomial Finset Filter
set_option autoImplicit false
set_option maxHeartbeats 1000000

def sampleFactor (S : Finset ℕ) (a : ℤ) : ℕ := if a = 0 then hitPeriod S else a.natAbs

def sampleProduct (P : ℤ[X]) (S : Finset ℕ) (N : ℕ) : ℕ :=
  ∏ k ∈ range N, sampleFactor S (P.eval (k:ℤ))

theorem sampleFactor_pos (S : Finset ℕ) (a : ℤ) : 0 < sampleFactor S a := by
  unfold sampleFactor
  split
  · exact prod_pos fun _ hp => (mem_filter.mp hp).2.pos
  · exact Int.natAbs_pos.mpr (by assumption)

theorem sampleProduct_pos (P : ℤ[X]) (S : Finset ℕ) (N : ℕ) : 0 < sampleProduct P S N :=
  prod_pos fun _ _ => sampleFactor_pos _ _

theorem hitPeriod_order {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) (h : p.Prime) :
    (hitPeriod S).factorization p = 1 := by
  rw [hitPeriod,Nat.factorization_prod (fun _ hq => (mem_filter.mp hq).2.ne_zero),
    Finset.sum_apply', sum_eq_single_of_mem p (mem_filter.mpr ⟨hp,h⟩)]
  · simp [h.factorization]
  · intro q hq hne
    rw [(mem_filter.mp hq).2.factorization,Finsupp.single_eq_of_ne hne.symm]

theorem valuationHit_sampleFactor (S : Finset ℕ) (w : ℕ → ℝ) (a : ℤ) :
    valuationHit S w a =
      ∑ p ∈ S with p.Prime, ((sampleFactor S a).factorization p:ℝ) * w p := by
  unfold valuationHit sampleFactor
  split
  · refine sum_congr rfl fun p hp => ?_
    rw [hitPeriod_order (mem_filter.mp hp).1 (mem_filter.mp hp).2,Nat.cast_one,one_mul]
  · refine sum_subset ?_ ?_
    · intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
    · intro p hp hn
      have h : p ∉ a.natAbs.primeFactors := fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hp).1⟩)
      rw [← Nat.support_factorization,Finsupp.notMem_support_iff] at h
      simp [h]

theorem sampleProduct_readout (P : ℤ[X]) (S : Finset ℕ) (N : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ range N, valuationHit S w (P.eval (k:ℤ))) =
      ∑ p ∈ S with p.Prime, ((sampleProduct P S N).factorization p:ℝ) * w p := by
  simp only [valuationHit_sampleFactor]
  rw [sum_comm,sampleProduct,Nat.factorization_prod (fun _ _ => (sampleFactor_pos _ _).ne')]
  refine sum_congr rfl fun p hp => ?_
  rw [Finset.sum_apply',Nat.cast_sum,Finset.sum_mul]

theorem valuationWindow_eq_product (P : ℤ[X]) (c : ℝ) (n : ℕ) :
    valuationWindow P c n =
      ∑ p ∈ momentWindow c n with p.Prime,
        ((sampleProduct P (momentWindow c n) (sampleLength c n)).factorization p:ℝ) *
          sampleWeight c n p :=
  sampleProduct_readout _ _ _ _

end FormalDerivativeRiemann.Dedekind
