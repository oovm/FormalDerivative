import FormalDerivativeRiemann.DedekindFrobEndpointCapacity

/-! An excess at p forces a whole set of supporting prime endpoints.
Only the last subthreshold endpoint is needed to bound their complement. -/
namespace FormalDerivativeRiemann.Dedekind
open NumberField Filter Topology Finset Polynomial FormalDerivativeElementary
open scoped Classical
attribute [local instance] complexSplitLift splittingLiftField
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {L : Type*} [Field L] [NumberField L]
local notation "G" => (L ≃ₐ[ℚ] L)

theorem generatorLogWeight_prime {g : G} {k : ℕ} (hw : 0 < generatorLogWeight g k) :
    k.Prime := by
  by_contra hn
  simp [generatorLogWeight, placeLogWeight, placePrimeMass, hn] at hw

/-- Every member of the initial window up to its last bad endpoint
also lies in the window ending at that bad endpoint. -/
theorem primeEndpoint_bad_mass (g : G) {q A : ℝ} {p : ℕ}
    (hq : 1 < q) (hp : 0 < p) (ha : 0 ≤ A) :
    ∑ k ∈ (scaledInterval 1 q (q / (p:ℝ))).filter (fun k => primeEndpointSum g q k ≤ A),
      generatorLogWeight g k ≤ A := by
  let S := (scaledInterval 1 q (q / (p:ℝ))).filter (fun k => primeEndpointSum g q k ≤ A)
  by_cases hs : S.Nonempty
  · let j := S.max' hs
    have hj : j ∈ S := max'_mem S hs
    obtain ⟨hj',hbad⟩ := mem_filter.mp hj
    obtain ⟨hlo,hjp⟩ := (mem_primeEndpoint hq hp).mp hj'
    have hj0 : 0 < j := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hlo
      exact (Nat.cast_nonneg p).not_gt hlo
    apply le_trans _ hbad
    apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => generatorLogWeight_nonneg g k)
    intro k hk
    have hm := (mem_primeEndpoint hq hp).mp (mem_filter.mp hk).1
    exact (mem_primeEndpoint hq hj0).mpr
      ⟨(Nat.cast_le.mpr hjp).trans_lt hm.1, le_max' S k hk⟩
  · change ∑ k ∈ S, generatorLogWeight g k ≤ A
    rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    exact ha

noncomputable def supportingEndpoints (g : G) (q A : ℝ) (p : ℕ) : Finset ℕ :=
  (scaledInterval 1 q (q / (p:ℝ))).filter fun k =>
    A < primeEndpointSum g q k ∧ 0 < generatorLogWeight g k

theorem mem_supportingEndpoints {g : G} {q A : ℝ} {p k : ℕ}
    (hq : 1 < q) (hp : 0 < p) (hk : k ∈ supportingEndpoints g q A p) :
    k.Prime ∧ (p:ℝ) < q*k ∧ k ≤ p ∧ A < primeEndpointSum g q k ∧
      0 < generatorLogWeight g k := by
  obtain ⟨h,hk'⟩ := mem_filter.mp hk
  exact ⟨generatorLogWeight_prime hk'.2, ((mem_primeEndpoint hq hp).mp h).1,
    ((mem_primeEndpoint hq hp).mp h).2,hk'⟩

theorem supportingEndpoints_mass (g : G) {q A : ℝ} {p : ℕ}
    (hq : 1 < q) (hp : 0 < p) (ha : 0 ≤ A) :
    primeEndpointSum g q p - A ≤ ∑ k ∈ supportingEndpoints g q A p, generatorLogWeight g k := by
  let S := scaledInterval 1 q (q / (p:ℝ))
  let bad := fun k => primeEndpointSum g q k ≤ A
  have hbad := primeEndpoint_bad_mass g hq hp ha
  have hd := sum_filter_add_sum_filter_not S bad (generatorLogWeight g)
  have he : ∑ k ∈ S.filter (fun k => ¬ bad k), generatorLogWeight g k =
      ∑ k ∈ supportingEndpoints g q A p, generatorLogWeight g k := by
    symm
    apply sum_subset
    · intro k hk
      obtain ⟨hm,hl,_⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨hm,not_le.mpr hl⟩
    · intro k hk hn
      obtain ⟨hm,hl⟩ := mem_filter.mp hk
      exact le_antisymm (le_of_not_gt fun hw =>
        hn (mem_filter.mpr ⟨hm,lt_of_not_ge hl,hw⟩)) (generatorLogWeight_nonneg g k)
  rw [← he, sub_le_iff_le_add, add_comm, primeEndpointSum]
  exact hd.ge.trans (add_le_add hbad le_rfl)

end FormalDerivativeRiemann.Dedekind
