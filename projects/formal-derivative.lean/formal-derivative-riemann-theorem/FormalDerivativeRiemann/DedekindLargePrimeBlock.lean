import FormalDerivativeRiemann.DedekindPrimeCancellation

/-! Large rational primes give disjoint blocks in the moving square.
The comparison uses the actual ideal count only after summing each signed row. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField ArithmeticFunction Finset Complex
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable (K : Type*) [Field K] [NumberField K]

def largePrimePairs (N : ℕ) (P : Finset ℕ) :=
  P.sigma fun p => Icc 1 (N/p)

theorem largePrime_short {N p : ℕ} (hp : N.sqrt < p) : N/p ≤ N.sqrt := by
  have hpos : 0 < p := by omega
  by_contra! h
  have he := (Nat.le_div_iff_mul_le hpos).mp h
  have hs := Nat.lt_succ_sqrt' N
  rw [sq] at hs
  exact hs.not_ge ((Nat.mul_le_mul (le_refl _) hp).trans he)

theorem largePrime_injective {N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ N.sqrt < p) :
    Set.InjOn (fun x : Σ _ : ℕ, ℕ => x.1*x.2) ↑(largePrimePairs N P) := by
  rintro ⟨p,i⟩ hi ⟨q,j⟩ hj (he : p*i = q*j)
  obtain ⟨hp,hi⟩ := mem_sigma.mp hi
  obtain ⟨hq,hj⟩ := mem_sigma.mp hj
  obtain ⟨hp',hpN⟩ := hP p hp
  obtain ⟨hq',hqN⟩ := hP q hq
  have hd : p ∣ q*j := he ▸ dvd_mul_right p i
  have hn : ¬p ∣ j := by
    intro h
    have hle := (mem_Icc.mp hj).2.trans (largePrime_short hqN)
    exact hpN.not_ge ((Nat.le_of_dvd (mem_Icc.mp hj).1 h).trans hle)
  have heq := (Nat.prime_dvd_prime_iff_eq hp' hq').mp ((hp'.dvd_mul.mp hd).resolve_right hn)
  subst q
  obtain rfl := Nat.eq_of_mul_eq_mul_left hp'.pos he
  rfl

theorem largePrime_signed {N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ N.sqrt < p) :
    ∑ x ∈ largePrimePairs N P, (inversePrefix K N.sqrt *
      (inversePrefix K N.sqrt * normCount K)) (x.1*x.2) =
      ∑ p ∈ P, normCount K p * inversePartial K (N/p) := by
  rw [largePrimePairs,sum_sigma]
  refine sum_congr rfl fun p hp => ?_
  rw [inversePartial,Finset.mul_sum]
  exact sum_congr rfl fun m hm => outer_prime_survivor K (hP p hp).1 (hP p hp).2
    ((mem_Icc.mp hm).2.trans (largePrime_short (hP p hp).2))

theorem largePrime_mass {N : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ N.sqrt < p) :
    ∑ p ∈ P, ‖normCount K p‖ * (∑ m ∈ Icc 1 (N/p), ‖normCount K m‖) ≤
      ∑ k ∈ Icc 1 N, ‖normCount K k‖ := by
  let f := fun x : Σ _ : ℕ, ℕ => x.1*x.2
  have hsub : (largePrimePairs N P).image f ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨⟨p,m⟩,hm,rfl⟩ := mem_image.mp hn
    obtain ⟨hp,hm⟩ := mem_sigma.mp hm
    have hpos := (hP p hp).1.pos
    exact mem_Icc.mpr ⟨Nat.mul_pos hpos (mem_Icc.mp hm).1,
      by change p*m ≤ N; rw [mul_comm]; exact (Nat.le_div_iff_mul_le hpos).mp (mem_Icc.mp hm).2⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f := fun k => ‖normCount K k‖)
    hsub (fun _ _ _ => norm_nonneg _))
  rw [sum_image (largePrime_injective hP),largePrimePairs,sum_sigma]
  refine le_of_eq (sum_congr rfl fun p hp => ?_)
  rw [Finset.mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hlt := ((mem_Icc.mp hm).2.trans (largePrime_short (hP p hp).2)).trans_lt (hP p hp).2
  have hd : ¬p ∣ m := fun h => hlt.not_ge (Nat.le_of_dvd (mem_Icc.mp hm).1 h)
  exact (norm_mul _ _).symm.trans (congrArg Norm.norm (normCount_fresh_prime K (hP p hp).1 hd).symm)

end FormalDerivativeRiemann.Dedekind
