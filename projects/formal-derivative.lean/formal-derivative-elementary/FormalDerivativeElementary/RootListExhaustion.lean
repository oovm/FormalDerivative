module

public import FormalDerivativeElementary.PrimeFieldFixedRoots
import Mathlib.Tactic

public section

/-! Injective reduction of a full list exhausts the reduced roots by the degree bound, without assuming splitting in the residue field. -/
namespace FormalDerivativeElementary
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Polynomial

theorem eval_zero_iff_in_root_list {E ι : Type*} [Field E] [Fintype ι] {P : E[X]}
    (hp : P ≠ 0) (hd : P.natDegree ≤ Fintype.card ι)
    (r : ι → E) (hr : Function.Injective r) (hz : ∀ i, P.eval (r i) = 0) (x : E) :
    P.eval x = 0 ↔ ∃ i, r i = x := by
  classical
  have hsub : univ.image r ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hz i))
  have he : univ.image r = P.roots.toFinset := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective _ hr,card_univ]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hd)
  rw [← IsRoot.def, ← mem_roots hp, ← Multiset.mem_toFinset, ← he]
  simp

theorem primeField_fixed_of_degree {p : ℕ} [Fact p.Prime] {E ι : Type*}
    [Field E] [CharP E p] [Fintype ι] (σ : ι → ι) (r : ι → E)
    (hr : Function.Injective r) (hf : ∀ i, r (σ i) = r i ^ p)
    (P : (ZMod p)[X]) (hm : P.Monic) (hd : P.natDegree ≤ Fintype.card ι)
    (hz : ∀ i, (P.map (ZMod.castHom (dvd_refl p) E)).eval (r i) = 0) :
    Nat.card {x : ZMod p // P.eval x = 0} = Nat.card {i : ι // σ i = i} :=
  primeField_fixed_roots σ r hr hf P (eval_zero_iff_in_root_list
    (hm.map _).ne_zero (natDegree_map_le.trans hd) r hr hz)

end FormalDerivativeElementary
