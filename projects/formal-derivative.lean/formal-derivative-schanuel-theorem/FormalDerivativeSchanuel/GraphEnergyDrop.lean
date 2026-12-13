import FormalDerivativeSchanuel.GraphMixedPartial

/-! If the Hermitian energy splits as a graph value plus a reflected
graph value, no coordinate can move in a direction not shared with
the conjugate graph. The two terms need not be constant. -/

namespace FormalDerivativeSchanuel.GraphHermitian
open AlgebraicIndependent
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] {S : Set ℂ} {x : ι → ℂ} {w v : ℂ}

theorem energy_partial_zero (D : Derivation ℤ ℂ ℂ)
    (hbar : ∀ s ∈ S, D (conj s) = 0) (hdir : ∀ s ∈ S, D s = 0 ∨ D s = 1)
    (hx : ∀ i, x i ∈ graphClosure S) (hw : w ∈ graphClosure S) (hv : v ∈ graphClosure S)
    (he : ∑ i, x i * conj (x i) = w + conj v) (i : ι) : D (x i) = 0 := by
  have h := congrArg (fun a => reflected D (D a)) he
  change reflected D (D (∑ j, x j * conj (x j))) = reflected D (D (w + conj v)) at h
  rw [map_sum,map_sum,map_add,(mixed_graph_zero D hbar hdir hv).1,add_zero,
    (mixed_graph_zero D hbar hdir hw).2] at h
  have hreal : ∑ j, Complex.normSq (D (x j)) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [Complex.ofReal_sum,← h]
    exact Finset.sum_congr rfl fun j _ => (mixed_normSq D hbar hdir (hx j)).symm
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Complex.normSq_nonneg (D (x j)))).mp hreal i (Finset.mem_univ i))

theorem energy_delete (hi : (matroid ℚ ℂ).Indep (S ∪ conj '' S))
    (hx : ∀ i, x i ∈ graphClosure S) (hw : w ∈ graphClosure S) (hv : v ∈ graphClosure S)
    (he : ∑ i, x i * conj (x i) = w + conj v) {s : ℂ} (hs : s ∈ S) (hns : s ∉ conj '' S)
    (i : ι) : x i ∈ graphClosure (S \ {s}) := by
  obtain ⟨D,hd,hkill⟩ := exists_graph_partial
    (hi.notMem_closure_sdiff_of_mem (show s ∈ S ∪ conj '' S from .inl hs))
  have hbar (a : ℂ) (ha : a ∈ S) : D (conj a) = 0 := by
    have hmem : conj a ∈ conj '' S := ⟨a,ha,rfl⟩
    exact hkill _ ⟨.inr hmem,fun e => hns ((Set.mem_singleton_iff.mp e) ▸ hmem)⟩
  have hdir (a : ℂ) (ha : a ∈ S) : D a = 0 ∨ D a = 1 := by
    by_cases h : a = s
    · exact .inr (h.symm ▸ hd)
    exact .inl (hkill _ ⟨.inl ha,h⟩)
  have hzero := energy_partial_zero D hbar hdir hx hw hv he i
  by_contra hn
  have hmem : x i ∈ graphClosure (insert s (S \ {s})) := by
    rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hs]
    exact hx i
  have hs' := Matroid.mem_closure_insert hn hmem
  have hk : D s = 0 := by
    refine kills_graphClosure D (fun a ha => ?_) hs'
    rcases ha with rfl | ha
    · exact hzero
    · exact hkill _ ⟨.inl ha.1,ha.2⟩
  exact zero_ne_one (hk.symm.trans hd)

end FormalDerivativeSchanuel.GraphHermitian
