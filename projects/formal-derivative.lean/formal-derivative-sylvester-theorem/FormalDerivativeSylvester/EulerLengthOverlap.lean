import FormalDerivativeSylvester.EulerLengthSquare

/-!
# Overlap inside the primes that are one modulo t

When t does not divide p-1, a source outside this class with length
divisible by t forces a shared target in the class, provided every
source inside it has the same length divisor. This includes t = p.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem length_overlap {p a M q t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (ht : t.Prime) (ht2 : t ≠ 2) (hn : ¬ t ∣ p-1)
    (hq : q ∈ M.primeFactors) (hq1 : ¬ t ∣ q-1) (hl : t ∣ M.factorization q+1)
    (hret : ∀ r ∈ M.primeFactors, t ∣ r-1 → t ∣ M.factorization r+1) :
    ∃ u ∈ M.primeFactors, t ∣ u-1 ∧ t < u ∧ u^2 ∣ (sigma 1 M).gcd M ∧
      ∃ r ∈ M.primeFactors, ∃ s ∈ M.primeFactors, r ≠ s ∧
        t ∣ r-1 ∧ (s = q ∨ t ∣ s-1) ∧ u ∣ residual p M r ∧ u ∣ residual p M s := by
  classical
  let T := M.primeFactors.filter (fun u => t ∣ u-1)
  have hhit : ∀ r ∈ M.primeFactors, t ∣ M.factorization r+1 →
      ∃ u ∈ T, u ∣ residual p M r := by
    intro r hr hrlen
    obtain ⟨u,hu,hut,_,hd⟩ := prime_length_witness (Nat.prime_of_mem_primeFactors hr) ht ht2 hrlen
    obtain ⟨hud,hum⟩ := row_prime_mem hp ha hp2 hpm hσ hr hu (fun h => hn (h ▸ hut)) hd
    exact ⟨u,Finset.mem_filter.mpr ⟨hum,hut⟩,hud⟩
  have hall : ∀ r : ℕ, ∃ u, r ∈ T → u ∈ T ∧ u ∣ residual p M r := by
    intro r
    by_cases hr : r ∈ T
    · obtain ⟨hrm,hrt⟩ := Finset.mem_filter.mp hr
      obtain ⟨u,hu,hd⟩ := hhit r hrm (hret r hrm hrt)
      exact ⟨u,fun _ => ⟨hu,hd⟩⟩
    · exact ⟨1,fun h => (hr h).elim⟩
  choose f hf using hall
  have hmap : Set.MapsTo f (↑T) (↑T) := fun r hr => (hf r hr).1
  have hpair : ∃ r ∈ T, ∃ s ∈ M.primeFactors, r ≠ s ∧
      (s = q ∨ t ∣ s-1) ∧ f r ∣ residual p M s := by
    by_cases hi : Set.InjOn f (↑T)
    · obtain ⟨u,hu,hd⟩ := hhit q hq hl
      obtain ⟨r,hr,he⟩ := Finset.surjOn_of_injOn_of_card_le f hmap hi le_rfl hu
      exact ⟨r,hr,q,hq,fun h => hq1 (h ▸ (Finset.mem_filter.mp (show r ∈ T from hr)).2),
        Or.inl rfl,by rwa [he]⟩
    · unfold Set.InjOn at hi
      push Not at hi
      obtain ⟨r,hr,s,hs,he,hne⟩ := hi
      obtain ⟨hsm,hst⟩ := Finset.mem_filter.mp (show s ∈ T from hs)
      exact ⟨r,hr,s,hsm,hne,Or.inr hst,by rw [he]; exact (hf s hs).2⟩
  obtain ⟨r,hr,s,hs,hne,hs1,hsd⟩ := hpair
  obtain ⟨hrm,hrt⟩ := Finset.mem_filter.mp hr
  obtain ⟨hu,hrd⟩ := hf r hr
  obtain ⟨hum,hut⟩ := Finset.mem_filter.mp hu
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hum).one_lt) hut
  have hM := (Nat.mem_primeFactors.mp hq).2.2
  refine ⟨f r,hum,hut,hlt.trans_lt (Nat.sub_lt (Nat.prime_of_mem_primeFactors hum).pos
    (by decide : 0 < 1)),?_,r,hrm,s,hs,hne,hrt,hs1,hrd,hsd⟩
  rw [sq, ← residual_product hp ha hp2 hM hpm hσ,
    ← Finset.prod_erase_mul _ (residual p M) hrm]
  exact mul_dvd_mul (dvd_trans hsd (Finset.dvd_prod_of_mem (residual p M)
    (Finset.mem_erase.mpr ⟨Ne.symm hne,hs⟩))) hrd

theorem euler_length_overlap {p a M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : Odd a) (hM : M ≠ 0) (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hl : ∀ q ∈ M.primeFactors, p ∣ M.factorization q+1) :
    ∃ u ∈ M.primeFactors, p ∣ u-1 ∧ p < u ∧ u^2 ∣ (sigma 1 M).gcd M := by
  obtain ⟨q,hq,_,hlt⟩ := first_plus_source hp hp4 ha hM hpm hσ
  have h1 := hp.one_lt
  have hq1 := (Nat.prime_of_mem_primeFactors hq).one_lt
  obtain ⟨u,hu,hd,hlt',hs,_⟩ := length_overlap hp (by omega) ha hpm hσ hp (by omega)
    (fun h => by have := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) h; omega) hq
    (fun h => by have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq1) h; omega)
    (hl q hq) (fun r hr _ => hl r hr)
  exact ⟨u,hu,hd,hlt',hs⟩

end FormalDerivativeSylvester.EulerSupplier
