import FormalDerivativeElementary.CosetObservations
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas

/-! Transfer simultaneous limits through the finite subgroup calculation.
No error is assumed uniform over a changing group. -/
namespace FormalDerivativeElementary
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {G ι : Type*} [Group G] [Fintype G] {l : Filter ι}
    {w : ι → ClassWeight G} {v : ClassWeight G}

theorem tendsto_generatorMass_of_cosets
    (hm : ∀ H : Subgroup G, Tendsto (fun i => cosetMoment (w i).val H) l
      (𝓝 (cosetMoment v.val H))) (H : Subgroup G) :
    Tendsto (fun i => generatorMass (w i).val H) l (𝓝 (generatorMass v.val H)) := by
  let _ := Fintype.ofFinite (Subgroup G)
  have hs (K : Subgroup G) :
      Tendsto (fun i => subgroupMass (w i).val K) l (𝓝 (subgroupMass v.val K)) := by
    have hc : (Nat.card (G ⧸ K) : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := G ⧸ K)).ne'
    simpa only [cosetMoment_eq, mul_div_cancel_left₀ _ hc] using
      (hm K).div_const (Nat.card (G ⧸ K) : ℝ)
  induction H using WellFoundedLT.induction with
  | ind H ih =>
    let S := univ.erase H
    have step : Tendsto (fun i => ∑ K ∈ S, if K ≤ H then generatorMass (w i).val K else 0)
        l (𝓝 (∑ K ∈ S, if K ≤ H then generatorMass v.val K else 0)) := by
      apply tendsto_finsetSum
      intro K hK
      by_cases hk : K ≤ H
      · simp only [hk, ↓reduceIte]
        exact ih K (lt_of_le_of_ne hk (mem_erase.mp hK).1)
      · simp only [hk, ↓reduceIte]
        exact tendsto_const_nhds
    have recover (u : ClassWeight G) : subgroupMass u.val H -
        (∑ K ∈ S, if K ≤ H then generatorMass u.val K else 0) = generatorMass u.val H := by
      rw [subgroupMass_split, ← add_sum_erase _ _ (mem_univ H), ite_eq_left le_rfl]
      exact add_sub_cancel_right _ _
    simpa only [recover] using (hs H).sub step

theorem tendsto_element_of_cosets
    (hm : ∀ H : Subgroup G, Tendsto (fun i => cosetMoment (w i).val H) l
      (𝓝 (cosetMoment v.val H))) (g : G)
    (hg : ∀ h : G, Subgroup.zpowers h = Subgroup.zpowers g → IsConj g h) :
    Tendsto (fun i => (w i).val g) l (𝓝 (v.val g)) := by
  let S := univ.filter (fun h : G => Subgroup.zpowers h = Subgroup.zpowers g)
  have hs : 0 < S.card := card_pos.mpr ⟨g, by simp [S]⟩
  have hne : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have mass (u : ClassWeight G) :
      generatorMass u.val (Subgroup.zpowers g) = (S.card : ℝ) * u.val g := by
    rw [generatorMass, ← sum_filter, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun h hh => (u.property (hg h (mem_filter.mp hh).2)).symm
  simpa only [mass, mul_div_cancel_left₀ _ hne] using
    (tendsto_generatorMass_of_cosets hm (Subgroup.zpowers g)).div_const (S.card : ℝ)

end FormalDerivativeElementary
