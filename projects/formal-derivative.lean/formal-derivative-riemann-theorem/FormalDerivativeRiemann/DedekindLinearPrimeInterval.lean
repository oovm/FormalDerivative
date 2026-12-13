import FormalDerivativeRiemann.DedekindPrimeIdealMean

/-! Extract a degree-one place from each large dyadic increment of the Euler readout. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Ideal Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

theorem linear_prime_dyadic :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n ∧
      ∃ P : PrimeIdeal K, P.val.inertiaDeg ℤ = 1 ∧ rationalBase P = p := by
  have h := splitTheta_mean K
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 5/4)),
    (h.comp h2).eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)),
    eventually_gt_atTop (0:ℕ)] with n hn hn' hp
  have np : (0:ℝ) < n := by exact_mod_cast hp
  have lo := (lt_div_iff₀ (show 0 < ((2*n:ℕ):ℝ) by positivity)).mp hn'
  have hi := (div_lt_iff₀ np).mp hn
  change 3/4 * ((2*n:ℕ):ℝ) < splitTheta K (2*n) at lo
  push_cast at lo
  have hlt : splitTheta K n < splitTheta K (2*n) := by linarith only [np,lo,hi]
  by_contra hno
  apply hlt.ne
  unfold splitTheta
  refine sum_subset (fun p hpn => Nat.mem_primesLE.mpr
    ⟨(Nat.mem_primesLE.mp hpn).1.trans (by omega),(Nat.mem_primesLE.mp hpn).2⟩) ?_
  intro p hpm hpn
  obtain ⟨hpu,hpr⟩ := Nat.mem_primesLE.mp hpm
  have hl : n < p := lt_of_not_ge fun he => hpn (Nat.mem_primesLE.mpr ⟨he,hpr⟩)
  have he : linearPrimes K p = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun P hP => ?_
    exact hno ⟨p,hpr,hl,hpu,P,(mem_linearPrimes K p P).mp hP⟩
  simp [splitWeight,linearMultiplicity,he]

end FormalDerivativeRiemann.Dedekind
