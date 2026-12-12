import FormalDerivativeSylvester.EulerHalfCrossing

/-!
# A directed transfer or a shared target in the plus half

If every output from the plus half stays there, each of its rows has
a largest residual prime there. Injectivity would cover that half, so
the incoming transfer from its complement necessarily repeats a target.
-/

namespace FormalDerivativeSylvester.EulerSupplier

open ArithmeticFunction

theorem plus_crossing_or_collision {p a j M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hj : 1 < j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M)) :
    (∃ q ∈ M.primeFactors, q ∣ p^j+1 ∧
      ∃ u ∈ M.primeFactors, ¬ u ∣ p^j+1 ∧ u ∣ residual p M q) ∨
    (∃ q ∈ M.primeFactors, q ∣ p^j+1 ∧ ∃ r ∈ M.primeFactors, q ≠ r ∧
      ∃ u ∈ M.primeFactors, u ∣ p^j+1 ∧ ¬ ExcludedMax p u ∧
        IsRowMax p M q u ∧ u ∣ residual p M r ∧ u^2 ∣ (sigma 1 M).gcd M) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro hn
  let T := M.primeFactors.filter (fun q => q ∣ p^j+1)
  have hall : ∀ q : ℕ, ∃ u, q ∈ T → u ∈ T ∧ ¬ ExcludedMax p u ∧ IsRowMax p M q u := by
    intro q
    by_cases hq : q ∈ T
    · obtain ⟨hqm,hqd⟩ := Finset.mem_filter.mp hq
      obtain ⟨u,hu,_,_,_,hmax,hok⟩ := plus_exit hp hp4 ha hM ho hsq hpm hσ hqm hqd
      have hd : u ∣ p^j+1 := by
        by_contra h
        exact hn ⟨q,hqm,hqd,u,hu,h,Nat.dvd_of_mem_primeFactors hmax.1⟩
      exact ⟨u,fun _ => ⟨Finset.mem_filter.mpr ⟨hu,hd⟩,hok,hmax⟩⟩
    · exact ⟨1,fun h => (hq h).elim⟩
  choose f hf using hall
  have hmap : Set.MapsTo f (↑T) (↑T) := fun q hq => (hf q hq).1
  have hpair : ∃ q ∈ T, ∃ r ∈ M.primeFactors, q ≠ r ∧ f q ∣ residual p M r := by
    by_cases hi : Set.InjOn f (↑T)
    · obtain ⟨r,hr,hrn,u,hu,hud,hur⟩ := (half_crossing hp (by omega) ha hj hM ho hpm hσ).resolve_left hn
      obtain ⟨q,hq,he⟩ := Finset.surjOn_of_injOn_of_card_le f hmap hi le_rfl
        (show u ∈ T from Finset.mem_filter.mpr ⟨hu,hud⟩)
      exact ⟨q,hq,r,hr,fun h => hrn (h ▸ (Finset.mem_filter.mp (show q ∈ T from hq)).2),
        by rwa [he]⟩
    · unfold Set.InjOn at hi
      push Not at hi
      obtain ⟨q,hq,r,hr,he,hne⟩ := hi
      exact ⟨q,hq,r,(Finset.mem_filter.mp (show r ∈ T from hr)).1,hne,
        by rw [he]; exact Nat.dvd_of_mem_primeFactors (hf r hr).2.2.1⟩
  obtain ⟨q,hq,r,hr,hne,hd⟩ := hpair
  obtain ⟨hqm,hqd⟩ := Finset.mem_filter.mp hq
  obtain ⟨hu,hok,hmax⟩ := hf q hq
  obtain ⟨hum,hud⟩ := Finset.mem_filter.mp hu
  refine ⟨q,hqm,hqd,r,hr,hne,f q,hum,hud,hok,hmax,hd,?_⟩
  rw [sq, ← residual_product hp (Nat.odd_iff.mpr (by omega)) (by omega) hM hpm hσ,
    ← Finset.prod_erase_mul _ (residual p M) hqm]
  exact mul_dvd_mul (dvd_trans hd (Finset.dvd_prod_of_mem (residual p M)
    (Finset.mem_erase.mpr ⟨Ne.symm hne,hr⟩))) (Nat.dvd_of_mem_primeFactors hmax.1)

/-- Squarefreeness is needed only at eligible maxima in the plus half. -/
theorem squarefree_plus_crossing {p a j M : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (ha : a+1 = 2*j) (hj : 1 < j) (hM : M ≠ 0) (ho : Odd M) (hsq : IsSquare M)
    (hpm : p.Coprime M) (hσ : sigma 1 (p^a*M) = 2*(p^a*M))
    (hthin : ∀ u ∈ M.primeFactors, u ∣ p^j+1 → ¬ ExcludedMax p u →
      ¬ u^2 ∣ (sigma 1 M).gcd M) :
    ∃ q ∈ M.primeFactors, q ∣ p^j+1 ∧
      ∃ u ∈ M.primeFactors, ¬ u ∣ p^j+1 ∧ u ∣ residual p M q := by
  apply (plus_crossing_or_collision hp hp4 ha hj hM ho hsq hpm hσ).resolve_right
  rintro ⟨_,_,_,_,_,_,u,hu,hd,hok,_,_,hs⟩
  exact hthin u hu hd hok hs

end FormalDerivativeSylvester.EulerSupplier
